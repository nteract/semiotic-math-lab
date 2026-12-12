# Which questions travel between charts?

Take two tables of nonnegative whole counts with the same cell order. If every amount disclosed by view A agrees across those tables, must each question in B have the same answer? `Answers A B` is that directional claim. It can hold one way, both ways, or neither way. Keep only the quantities that the chart really makes available, including any readable annotations.

## What Lean checks

- `transfer` takes a recipe. A nonzero multiple of the question equals an integer combination of available readings. Applying the combination to either table gives the same answer.
- `obstruction` takes an exchange. All visible rows are silent on that exchange and a requested row moves. The positive and negative parts are nonnegative tables giving identical readings and different answers. This defeats even a nonlinear decoder that only sees those readings.
- `compose` lets a comparison carry on through an intermediate view. Every input the next comparison depends on must be available.
- `prune` rules out every set of annotations silent on a counterexample. `minimum` proves smallest cardinality given a working set, valid counterexamples and coverage of every cheaper option.
- `interval` and `recover` give the attainable range for one cell of a two-by-two table with fixed margins and the reconstruction of the others. For 100 loans with 60 from Hill and 45 returned to Hill, the Hill-to-Hill cell can be any whole number from 5 through 45. The crossing count is 105 minus twice that cell.

## Replay

Use the [lab toolchain](../lean-environment.md) with Lean, leanexport, nanoda_bin and Python on PATH. Run the following from this directory. Point `runtime` at a checkout of the corresponding Semiotic 4 experiment with the comparison API and book example.

```sh
runtime=/path/to/semiotic/experiments/semiotic-4
npm --prefix "$runtime/packages/static-host" run build
work=$(mktemp -d)
node replay.mjs "$runtime" "$work/Replay.lean"
bash check.sh "$work/Replay.lean"
```

The replay calls the built public WebAssembly host, checks the marks against a separate specification on all 41 feasible tables, and reconstructs all four routes from either sufficient note. It generates Lean obligations for the returned recipes and exchanges, including the unsuccessful note. Run `bash check.sh` alone for the general theorems, axiom audit, external kernel check and negative mutations.

The proof concerns exact integer readings. It assumes the author supplied the right cells and disclosed quantities. The replay checks this example. It does not certify arbitrary Rust executions, floating-point evaluation, visual perception or learning. This experiment is separate from the pinned graduation receipt.
