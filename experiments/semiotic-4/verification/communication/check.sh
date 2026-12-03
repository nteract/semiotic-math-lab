#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
write=false
if [[ ${1:-} == --write ]]; then write=true; shift; fi
case "$#:$write" in
  0:false) shipping= ;;
  1:*) shipping=$(cd "$(dirname "$1")" && pwd)/$(basename "$1") ;;
  *) echo 'Usage: bash check.sh [--write] [candidate-grounding.mjs]' >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/*.lean "$here/../proofs/AxiomPolicy.lean" "$work/"
cd "$work"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version | grep 'version 4.36.0'
for module in Grounding AxiomPolicy; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
lean -DwarningAsError=true -o Audit.olean Audit.lean | tee audit.log
roots=()
while read -r root; do roots+=("$root"); done < <(sed -n 's/^EXPORTED //p' audit.log)
test "${#roots[@]}" -eq 8
sh "$here/../recheck-export.sh" Audit "${roots[@]}"
lean -DwarningAsError=true --run Emit.lean > body.mjs
node "$here/stamp.mjs" "$here" body.mjs > grounding.mjs
lean -DwarningAsError=true --run Emit.lean --cases > cases.json
if [[ -n "$shipping" && "$write" == false ]]; then
  cmp "$shipping" grounding.mjs
  node "$here/check-policy.mjs" "$shipping" cases.json
else
  node "$here/check-policy.mjs" "$work/grounding.mjs" cases.json
fi
python3 "$here/../check-theorem-mutations.py" "$here" "$work" <<'JSON'
[
  ["stale source admitted", "Grounding", "stale_iff", "| .stale => logic.neg o.sameSource", "| .stale => logic.conj o.sameSource (logic.neg o.sameSource)"],
  ["partial absence declared before coverage", "Grounding", "absent_iff", "(.missingCoverage, .incomplete),\n   (.missingTarget, .notFound)", "(.missingTarget, .notFound),\n   (.missingCoverage, .incomplete)"],
  ["arithmetic accepts missing values", "Grounding", "nonNumeric_iff", "logic.conj o.needsNumeric (logic.lt o.numeric o.matched)", "logic.conj o.needsNumeric (logic.lt o.matched o.numeric)"]
]
JSON
if [[ "$write" == true ]]; then cp grounding.mjs "$shipping"; fi
