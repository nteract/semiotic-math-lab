# Which windows own this observation?

A fixed window counts a finite observation once exactly when the published
start is at or before its time and the published end is strictly later.
Retention can remove windows. Different hopping windows may own the same
observation. At width 0.1, the number 0.6 lies below the grid edge 6 × 0.1
in binary64. Computing a separate end as 0.5 + 0.1 used to lose that sample.

## Proof boundary

`WindowOwnership.lean` works over ordered integers. Given monotone endpoints,
the two cuts around the last eligible start and the two around the first
eligible end determine the entire band of owners. Consecutive integer keys
enumerate exactly that band without duplicates. Whole-hop widths share a
grid for starts and ends. A tumbling window has one owner per sample.
Counting commutes with concatenating batches and conserves multiplicity when
an interval is split, including at duplicate event times.

Monotone rounding is an assumption. The proof does not establish IEEE
arithmetic, quotient correction, retention, statistics other than count, or
the correctness of compiled code. The runtime must validate representability
and cuts. The replay checks observable consequences separately.

## Runtime checks

Run from the product's `experiments/semiotic-4` with `proof` set to the absolute
path of this directory and Lean 4.36.0, leanexport and nanoda on PATH. The
workflow installs these with `verification/setup-lean.sh DIR --kernel-only`
in the lab and sources `DIR/kernel-env.sh`.

```sh
rustup target add wasm32-unknown-unknown
cargo build --locked --release -p semiotic4-static --bin semiotic4-static
cargo build --locked --release --target wasm32-unknown-unknown -p semiotic-static-wasm
work=$(mktemp -d)
node "$proof/replay.mjs" target/release/semiotic4-static \
  target/wasm32-unknown-unknown/release/semiotic_static_wasm.wasm "$work/Replay.lean"
bash "$proof/check.sh" "$work/Replay.lean"
```

An independent scan constructs candidate intervals and checks every timestamp
against them without dividing timestamps by a hop. It compares complete
retained rows (IDs, boundaries, counts and extrema) for native single-batch
and WASM chunked ingestion. The two original regressions also become concrete
Lean count equalities by mapping finite endpoint and sample bits to ordered
integer ranks, identifying signed zeros. The axiom audit and independent
kernel check cover the general theorems and these equalities. Four mutated
claims must fail. The JS decoder and conversion to ranks remain trusted.

With `--measure` in place of the output path, the same adversarial corpus
reports mismatches without generating proofs. At Semiotic `4fcc9aec3`, 68
of 75 cases differed per engine. At `7645202b5`, both matched all 75
(7,211 samples and 1,953 expected retained windows). This targeted corpus
does not estimate production failure rates. Standalone CI uses that corrected
runtime commit. A product workflow call builds the calling revision instead.
