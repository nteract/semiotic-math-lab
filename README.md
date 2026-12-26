# Semiotic math lab

This repository owns Semiotic 4’s formal models, source extraction, independent proof kernels, reference oracles, comparative studies and verified galleries. The shipping library lives in [nteract/semiotic](https://github.com/nteract/semiotic/tree/experiment/semiotic-4-rust-lean/experiments/semiotic-4).

[Comparing charts](experiments/semiotic-4/verification/analogies/README.md) asks when a chart preserves the answer to a question, how to exhibit what it lost and which annotations recover it.

## Reproduce the laboratory

Read `runtime.lock.json` for the exact shipping source revision. Clone the two repositories into sibling directories, then run these commands from this repository with Node 22 or newer, Git and tar available.

```sh
git -C ../semiotic fetch origin
git -C ../semiotic worktree add --detach ../pinned-runtime "$(node -p "require('./runtime.lock.json').commit")"
node tools/prepare.mjs ../pinned-runtime ../proof-work
node tools/receipt.mjs ../pinned-runtime
cd ../proof-work/experiments/semiotic-4
```

The workspace combines a clean Git archive of that commit with the tracked research sources. The pinned runtime checkout stays intact. See the [toolchain](experiments/semiotic-4/verification/lean-environment.md), [guarantee inventory](experiments/semiotic-4/verification/guarantees.md), and [extraction procedure](experiments/semiotic-4/verification/extraction.md). The [certification workflow](.github/workflows/certify.yml) gives exact commands for every job, including native and WASM execution, independent kernel checks and rejection of forged witnesses.

## What a registered claim proves

Each family in the version 2 receipt names its source modules and the qualified theorems used to support its claims. The certification job compiles those modules and their local imports from fresh sources. It checks that each declaration is a theorem defined by the stated module, applies the common axiom policy to its transitive dependencies, and exports every registered root to the independent nanoda kernel. The family suites also replay requests, returned witnesses and forged-certificate cases. A reviewer checks that a theorem's hypotheses, objective and search space apply to the runtime change. [Family registry](claims.json) · [Declaration audit](tools/check-claims.py) · [Axiom policy](experiments/semiotic-4/verification/proofs/AxiomPolicy.lean)

| Families | Example theorem roots | Mathematical scope |
| --- | --- | --- |
| Axis labels | `AxisLabels.optimal_for_sorted`, `AxisLabels.global_best` | Compatible measured intervals within a plan and comparison across admitted plans. |
| Annotations | `AnnotationPlacement.priority_sequence_optimal` | Priority-ordered lexicographic placement among the specified slots. |
| Physics | `PhysicsFrame.checkGlobal_sound`, `PhysicsFrame.checkSeparable_sound` | Feasible discrete terminal positions, including configurations that reach independent displacement and separation bounds. |
| Force and orbit | `DiskClearance.attained`, `DiskClearance.minimal`, `DiskClearance.minimumTicks`, `DiskClearance.impossible` | Least uniform expansion for the clearance constraints on fixed centers, with display rounding or an infeasibility witness. |
| Treemap and circlepack | `TreemapStrips.thresholdLower`, `TreemapStrips.thresholdUpper`, `OrderedShelves.table_lower` | Ordered treemap strips and height bounds for ordered shelves. |
| Layered DAG and Sankey | `LayeredOptimality.layout_interval`, `LayeredOptimality.column_certificate` | Crossing and ordering bounds over the legal layer orders. For Sankey, `FlowPorts.strips_optimal` covers adjacent strips at fixed node order. |
| Process | `ProcessArrangement.raw_globally_minimal`, `ProcessArrangementTimed.interval`, `ProcessPathCertificate.optimal` | Fixed lane permutations and timed structural, geometric or path-specific objectives under each theorem's assumptions. |
| Process inventory | `ProcessInventory.scan_minimum`, `ProcessInventory.leastCapacity`, `ProcessInventory.minimumBending` | Least opening stock and aggregate fixed-lane capacity for ordered event histories. Minimum squared-acceleration cost among finite rational cubic splines with fixed endpoints and horizontal end tangents. [Model and replay](experiments/semiotic-4/verification/network/ProcessInventory.md) |
| Circular Sankey | `CircularAssignment.weakDual`, `CircularAssignment.minimumAccess`, `ReturnTracks.minimum_of_clique` | Capacity and access objectives for return-side assignments, and track lower bounds for fixed sides. Forward port ordering has its own fixed-node theorem. |
| Arc, radial, chord and matrix | `OrderedLayouts.quartetBound`, `OrderedLayouts.matrixOptimal` | Alternating endpoint pairs in ordered diagrams and weighted matrix arrangements. |
| Tree, cluster and partition | `HierarchyOrder.lower_bound`, `HierarchyOrder.complete` | Dominance and cost bounds for legal sibling orders. Tree and cluster also register `BranchPlacement.global_minimum` for horizontal branch travel at fixed leaf positions. |

With the pinned mathlib environment active, run `python3 tools/check-claims.py` from the lab checkout. This validates every entry in `claims.json`, including newly added modules. The full lab certification additionally runs the family replay suites.

## Graduate a change

1. Push a candidate runtime commit to the shipping repository. Set the full Git SHA in `runtime.lock.json` in a lab PR. Update the relevant formal statements, reference oracles and `claims.json`. For a new algorithm, a reviewer must check that the listed theorem actually covers the cost, candidate space and hard constraints in the runtime proposal.
2. In the combined workspace, run the relevant emitters with `--write` and copy updated policies to the candidate. Use `node tools/receipt.mjs /path/to/candidate --stamp` to refresh source-digest headers. Commit those bytes in the shipping branch, then pin that commit in the lab.
3. On the clean candidate checkout run `node tools/receipt.mjs /path/to/candidate --record`. Commit the receipt. The certification workflow recomputes it from the pinned sources and checks the proof suites. Merge the reviewed lab PR, then wait for a successful certification run on the resulting main commit.
4. Put that immutable lab commit and its exported policies in the shipping promotion record. The shipping gate checks the external run, recomputes the candidate source digest, and compares baseline and candidate release WASM on the shipping repository’s protected corpus. A passing lab run by itself cannot graduate a solver.

The initial receipt records the pre-split runtime. Each theorem applies within its documented mathematical model. The network portfolio and physics candidate-pool results, for example, do not establish a global optimum across all possible drawings.

## Automatic candidate checks

The [chart answer admission proof](experiments/semiotic-4/verification/communication/README.md) covers source matching, partial coverage and per-target numeric witnesses. Its emitter and cross-language checks run in the kernel job and can be exercised independently.

Semiotic's formal lane calls the pinned certification workflow with read-only permissions. On a shipping PR the laboratory checks out the PR head, overlays its own proof sources and runs extraction, mutation tests, Lean and nanoda against that candidate. The candidate run is visible on the shipping PR. The reviewed receipt used for solver graduation comes from a separate green main-branch push in this repository. Local experiments can compare a committed candidate with `node tools/prepare.mjs PATH_TO_RUNTIME NEW_DIRECTORY FULL_CANDIDATE_SHA`.
