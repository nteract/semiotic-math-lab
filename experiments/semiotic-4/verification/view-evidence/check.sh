#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/{ViewEvidence,Audit}.lean "$here/../proofs/AxiomPolicy.lean" "$work/"
cd "$work"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version | grep 'version 4.36.0'
for module in ViewEvidence AxiomPolicy Audit; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" || { cat "$module.log" >&2; exit 1; }
done
roots=()
while read -r root; do roots+=("$root"); done < <(sed -n 's/^EXPORTED //p' Audit.log)
test "${#roots[@]}" -eq 8
sh "$here/../recheck-export.sh" Audit "${roots[@]}"
python3 "$here/../check-theorem-mutations.py" "$here" "$work" <<'JSON'
[
  ["count a shared reading as a discriminator","ViewEvidence","enough_iff_hits","read s x ≠ read s y","read s x = read s y"],
  ["keep the removed view","ViewEvidence","private_iff","chosen w ∧ w ≠ v","chosen w ∧ w = v"],
  ["reject a tied optimum","ViewEvidence","minimum_iff","cost p < cost chosen","cost p ≤ cost chosen"]
]
JSON
