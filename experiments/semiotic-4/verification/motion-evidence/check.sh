#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/{MotionEvidence,Audit}.lean "$here/../proofs/AxiomPolicy.lean" "$work/"
cd "$work"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version | grep 'version 4.36.0'
for module in MotionEvidence AxiomPolicy Audit; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" || { cat "$module.log" >&2; exit 1; }
done
roots=()
while read -r root; do roots+=("$root"); done < <(sed -n 's/^EXPORTED //p' Audit.log)
test "${#roots[@]}" -eq 10
sh "$here/../recheck-export.sh" Audit "${roots[@]}"
python3 "$here/../check-theorem-mutations.py" "$here" "$work" <<'JSON'
[
  ["accept two tangent sectors","MotionEvidence","closing_iff","((0 < p ∧ 0 < q) ∨ (0 < s ∧ 0 < t))","((0 < p ∨ 0 < q) ∨ (0 < s ∨ 0 < t))"],
  ["reject a single tangent ray","MotionEvidence","closing_iff","0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ s ∧ 0 ≤ t","0 < p ∧ 0 < q ∧ 0 < s ∧ 0 < t"],
  ["use the sum of world velocities","MotionEvidence","closing","dot d a - dot d b","dot d a + dot d b"]
]
JSON
