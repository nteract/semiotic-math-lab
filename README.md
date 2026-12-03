# Semiotic math lab

This repository owns Semiotic 4’s formal models, source extraction, independent proof kernels, reference oracles, comparative studies and verified galleries. The shipping library lives in [nteract/semiotic](https://github.com/nteract/semiotic/tree/experiment/semiotic-4-rust-lean/experiments/semiotic-4).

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

## Graduate a change

1. Push a candidate runtime commit to the shipping repository. Set the full Git SHA in `runtime.lock.json` in a lab PR. Update the relevant formal statements, reference oracles and `claims.json`. For a new algorithm, a reviewer must check that the listed theorem actually covers the cost, candidate space and hard constraints in the runtime proposal.
2. In the combined workspace, run the relevant emitters with `--write` and copy updated policies to the candidate. Use `node tools/receipt.mjs /path/to/candidate --stamp` to refresh source-digest headers. Commit those bytes in the shipping branch, then pin that commit in the lab.
3. On the clean candidate checkout run `node tools/receipt.mjs /path/to/candidate --record`. Commit the receipt. The certification workflow recomputes it from the pinned sources and checks the proof suites. Merge the reviewed lab PR, then wait for a successful certification run on the resulting main commit.
4. Put that immutable lab commit and its exported policies in the shipping promotion record. The shipping gate checks the external run, recomputes the candidate source digest, and compares baseline and candidate release WASM on the shipping repository’s protected corpus. A passing lab run by itself cannot graduate a solver.

The initial receipt records the pre-split runtime. Each theorem applies within its documented mathematical model. The network portfolio and physics candidate-pool results, for example, do not establish a global optimum across all possible drawings.
