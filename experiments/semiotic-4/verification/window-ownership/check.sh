#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/{WindowOwnership,Audit}.lean "$here/../proofs/AxiomPolicy.lean" "$work/"
if [[ $# == 1 ]]; then cp "$1" "$work/Replay.lean"; fi
cd "$work"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version | grep 'version 4.36.0'
for module in WindowOwnership AxiomPolicy Audit; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" || { cat "$module.log" >&2; exit 1; }
done
roots=()
while read -r root; do roots+=("$root"); done < <(sed -n 's/^EXPORTED //p' Audit.log)
test "${#roots[@]}" -eq 10
sh "$here/../recheck-export.sh" Audit "${roots[@]}"
if [[ -f Replay.lean ]]; then
  lean -DwarningAsError=true -o Replay.olean Replay.lean
  sh "$here/../recheck-export.sh" Replay WindowReplay.checked
fi
python3 "$here/../check-theorem-mutations.py" "$here" "$work" <<'JSON'
[
  ["include the right endpoint", "WindowOwnership", "exact_band", "start k ≤ t ∧ t < stop k", "start k ≤ t ∧ t ≤ stop k"],
  ["skip the earliest hopping window", "WindowOwnership", "whole_hops", "↔ last + 1 - width ≤ k", "↔ last + 2 - width ≤ k"],
  ["repeat the first visited index", "WindowOwnership", "indices_unique", "first + (j : Int)", "first + (j / 2 : Nat)"],
  ["count a boundary in both halves", "WindowOwnership", "count_split", "lo ≤ t ∧ t < hi", "lo ≤ t ∧ t ≤ hi"]
]
JSON
