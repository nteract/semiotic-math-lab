#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/{Analogies,Metaphors,Audit}.lean "$here/../proofs/AxiomPolicy.lean" "$work/"
if [[ $# == 1 ]]; then cp "$1" "$work/Replay.lean"; fi
cd "$work"
export LEAN_PATH=".:${LEAN_PATH:-}"
for module in Analogies Metaphors AxiomPolicy Audit; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" || { cat "$module.log" >&2; exit 1; }
done
roots=()
while read -r root; do roots+=("$root"); done < <(sed -n 's/^EXPORTED //p' Audit.log)
test "${#roots[@]}" -eq 23
sh "$here/../recheck-export.sh" Audit "${roots[@]}"
if [[ -f Replay.lean ]]; then
  lean -DwarningAsError=true -o Replay.olean Replay.lean
  sh "$here/../recheck-export.sh" Replay AnalogyReplay.checked
fi
python3 "$here/../check-theorem-mutations.py" "$here" "$work" <<'JSON'
[
  ["lose the scale", "Analogies", "scale_dot", "a.map (d * ·)", "a.map ((d+1) * ·)"],
  ["reverse the negative part", "Analogies", "split", "max (-k) 0)", "max k 0)"],
  ["permit a zero divisor", "Analogies", "transfer", "(nz : d ≠ 0)", "(nz : d ≥ 0)"],
  ["drop a cheaper subset", "Analogies", "minimum", "m.length < chosen.length", "m.length + 1 < chosen.length"],
  ["erase an attainable endpoint", "Analogies", "interval", "x ≤ min h r", "x < min h r"],
  ["omit a direction", "Analogies", "recover", "b+c = h+r-2*x", "b = h+r-2*x"],
  ["let either panel answer a shared question", "Metaphors", "common", "Reads a q ∧ Reads b q", "Reads a q ∨ Reads b q"],
  ["omit a binary axis", "Metaphors", "step", "p.length + s.length + 1 = n", "p.length + s.length + 2 = n"],
  ["allow odd inconsistencies", "Metaphors", "crossing", "((g : Int) - d) % 2 = 0", "True"],
  ["round down a fractional bound", "Metaphors", "tripleWeight", "bc - n + 1", "bc - n + 0"],
  ["ignore the value of joint answers", "Metaphors", "keepSource", "extra ≤ loss + joint", "extra ≤ loss + 0"],
  ["supply a constant label", "Metaphors", "levelAnchor", "level w + k)", "level w + 0)"]
]
JSON
