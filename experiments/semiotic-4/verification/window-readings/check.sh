#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
candidate=${1:-}
if [[ -n "$candidate" ]]; then candidate=$(cd "$(dirname "$candidate")" && pwd)/$(basename "$candidate"); fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/*.lean "$here/../proofs/AxiomPolicy.lean" "$work/"
cd "$work"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version | grep 'version 4.36.0'
for module in WindowReadings AxiomPolicy Audit; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log"
done
roots=()
while read -r root; do roots+=("$root"); done < <(sed -n 's/^EXPORTED //p' Audit.log)
test "${#roots[@]}" -eq 8
sh "$here/../recheck-export.sh" Audit "${roots[@]}"
lean -DwarningAsError=true --run Emit.lean > window-threshold.mjs
if [[ -n "$candidate" ]]; then cmp "$candidate" window-threshold.mjs; fi
python3 "$here/../check-theorem-mutations.py" "$here" "$work" <<'JSON'
[
  ["substitute the minimum for any", "WindowReadings", "any_iff", "| .any => .maximum", "| .any => .minimum"],
  ["accept equality at the threshold", "WindowReadings", "all_iff", "threshold < (boundary q).read b", "threshold ≤ (boundary q).read b"],
  ["shift the source position of a record high", "WindowReadings", "suffix_first", "then (i, v) :: recordsAfter v xs", "then (i + 1, v) :: recordsAfter v xs"]
]
JSON
