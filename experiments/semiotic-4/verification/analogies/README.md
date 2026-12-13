# Which questions travel between charts?

Take two tables of nonnegative whole counts with the same cell order. If every amount disclosed by view A agrees across those tables, must each question in B have the same answer? `Answers A B` is that directional claim. It can hold one way, both ways, or neither way. Keep only the quantities that the chart really makes available, including any readable annotations.

## What Lean checks

- `transfer` takes a recipe. A nonzero multiple of the question equals an integer combination of available readings. Applying the combination to either table gives the same answer.
- `obstruction` takes an exchange. All visible rows are silent on that exchange and a requested row moves. The positive and negative parts are nonnegative tables giving identical readings and different answers. This defeats even a nonlinear decoder that only sees those readings.
- `compose` lets a comparison carry on through an intermediate view. Every input the next comparison depends on must be available.
- `prune` rules out every set of annotations silent on a counterexample. `minimum` proves smallest cardinality given a working set, valid counterexamples and coverage of every cheaper option.
- `interval` and `recover` give the attainable range for one cell of a two-by-two table with fixed margins and the reconstruction of the others. For 100 loans with 60 from Hill and 45 returned to Hill, the Hill-to-Hill cell can be any whole number from 5 through 45. The crossing count is 105 minus twice that cell.

## Extending the comparison

[Metaphors.lean](Metaphors.lean) lifts the comparison from additive readings to arbitrary observations. `common` characterizes what either chart can disclose by itself. The equality of an answer propagates along chains whose steps may alternate between the two charts. `retain` and `complement` separate this from what the charts can disclose together. Projecting two Boolean fields to one field each provides a minimal example where a question needs both.

For any number of binary attributes, `step` propagates a difference across the binary cube when two tables agree on every margin omitting one attribute. `oneCell` proves that the all-true cell fixes the entire table under that hypothesis. `collision` constructs two nonnegative tables that agree on all those margins and disagree at every cell. With four attributes the hypothesis requires all four three-way margins. Pairwise panels no longer suffice.

`crossing` proves the range and parity condition for two nonnegative directed counts given their net and gross values. Further restrictions apply to fixed margins. `levelAnchor` proves recovery from relative levels and a statistic equivariant under an additive shift. `peakShift` checks the peak example for four readings. These results do not assume a probability distribution.

## Choosing the next view

`tripleWeight` gives necessary and sufficient bounds for the weight in three sets together from the total and the three inclusive pair weights. Subtract the proposed triple amount from each pair and put all leftover weight in the empty set. Every integer in the interval has such a witness. This permits arbitrary nonnegative integer mass, with no known singles, individual weights or membership constraints.

`keepSource` gives the exact break-even price of adding the familiar panel back. Recoverable losses, questions requiring both panels and lost direct readings pay for that extra effort. This uses an additive utility and presupposes both options meet all hard requirements. Neither the weights nor a reader's competence follow from the arithmetic.

## Replay

Use the [lab toolchain](../lean-environment.md) with Lean, leanexport, nanoda_bin and Python on PATH. Run the following from this directory. Point `runtime` at a checkout of the corresponding Semiotic 4 experiment with the comparison API and book example.

```sh
runtime=/path/to/semiotic/experiments/semiotic-4
npm --prefix "$runtime/packages/static-host" run build
work=$(mktemp -d)
node replay.mjs "$runtime" "$work/Replay.lean"
bash check.sh "$work/Replay.lean"
```

The replay calls the built public WebAssembly host, checks the marks against a separate specification on all 41 feasible tables, and reconstructs all four routes from either sufficient note. It generates Lean obligations for the returned recipes and exchanges, including the unsuccessful note. It requires each chosen annotation to come from the offered menu and each formula to reference a visible mark by ID. A different mark with the same coefficients cannot stand in for a hidden reading. It also checks all successful binary reconstruction formulas, each initial obstruction sampled by the harness, and failures after revealing only the all-true cell in the adjacent-pair and four-attribute pairwise cases. The general rank argument for menu size is in the runtime guide. The replay checks concrete recoveries and obstructions. It also checks both runtime endpoints for five triple-weight inputs, including a sum outside the safe integer range. The rank argument remains a paper proof. Run `bash check.sh` alone for the general theorems, axiom audit, external kernel check and negative mutations.

The proof concerns exact integer readings. It assumes the author supplied the right cells and disclosed quantities. The replay checks this example. It does not certify arbitrary Rust executions, floating-point evaluation, visual perception or learning. This experiment is separate from the pinned graduation receipt.
