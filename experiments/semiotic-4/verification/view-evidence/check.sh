#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/{ViewEvidence,Publication,Disclosure,Margin,Attribution,Audit}.lean "$here/../proofs/AxiomPolicy.lean" "$work/"
if [[ $# -gt 0 ]]; then
  node "$here/replay.mjs" "$1" > "$work/Replay.lean"
fi
cd "$work"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version | grep 'version 4.36.0'
for module in ViewEvidence Publication Disclosure Margin Attribution AxiomPolicy Audit; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" || { cat "$module.log" >&2; exit 1; }
done
# nanoda recursively reduces the concrete string comparisons in the
# attribution witnesses. The default 8 MiB main stack can overflow on macOS.
recheck() (
  local size
  size=$(ulimit -s)
  if [[ "$size" != unlimited && "$size" -lt 49152 ]]; then
    ulimit -S -s 49152
  fi
  sh "$here/../recheck-export.sh" "$@"
)
roots=()
while read -r root; do roots+=("$root"); done < <(sed -n 's/^EXPORTED //p' Audit.log)
test "${#roots[@]}" -eq 34
recheck Audit "${roots[@]}"
if [[ -f Replay.lean ]]; then
  lean -DwarningAsError=true -o Replay.olean Replay.lean > Replay.log || { cat Replay.log >&2; exit 1; }
  replay=()
  while read -r root; do replay+=("$root"); done < <(sed -n 's/^EXPORTED //p' Replay.log)
  test "${#replay[@]}" -eq 29
  recheck Replay "${replay[@]}"
fi
python3 "$here/../check-theorem-mutations.py" "$here" "$work" <<'JSON'
[
  ["compare only the left contribution","Attribution","membership","decide (before k ≠ after k)","decide ((before k).1 ≠ (after k).1)"],
  ["credit the first of several edits","Attribution","singleton","| [k] => some k","| k :: _ => some k"],
  ["reverse the old gap","Margin","deltas","(t oldLeft - t oldRight)","(t oldRight - t oldLeft)"],
  ["charge a move to one side","Margin","move","(t newRight + r)","(t newRight + 2 * r)"],
  ["ignore a before value","Margin","required","(t oldLeft - t oldRight)","(t oldLeft - t oldLeft)"],
  ["ignore request identity","Publication","stale","if report = project s rows","if { report with stamp := s } = project s rows"],
  ["drop zero inputs","Publication","reachable","decide (key r = group)","decide (key r = group) && r.amount != 0"],
  ["expose hidden records","Disclosure","membership","rows.filter fun r => showId r.1","rows.filter fun r => !(showId r.1)"],
  ["ignore undisclosed denominator","Disclosure","mean_independent","some (r.total, r.count)","some (r.total, r.visible.length)"],
  ["drop hidden zero amounts","Disclosure","conservation","!(showId r.1)","!(showId r.1) && r.2 != 0"],
  ["inflate each bar","Publication","published_bar","(k, net inputs, s.revision, inputs)","(k, net inputs + 1, s.revision, inputs)"],
  ["count a shared reading as a discriminator","ViewEvidence","enough_iff_hits","read s x ≠ read s y","read s x = read s y"],
  ["keep the removed view","ViewEvidence","private_iff","chosen w ∧ w ≠ v","chosen w ∧ w = v"],
  ["reject a tied optimum","ViewEvidence","minimum_iff","cost p < cost chosen","cost p ≤ cost chosen"]
]
JSON
