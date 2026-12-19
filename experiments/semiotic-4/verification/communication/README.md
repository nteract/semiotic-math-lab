# Grounded answers from partial chart evidence

A chart reader can look up an observed ID while more pages remain. It needs coverage of the full query scope before reporting that an ID is absent. Even knowing the total row count leaves two possible completions with identical observations and different answers. The same obstruction applies to an exact maximum when the remaining values admit an arbitrarily large number. This is an application of completion-based semantics for incomplete information. [How to Define Certain Answers](https://ijcai.org/proceedings/2015/609)

The shared admission policy examines source identity and revision, coverage, requested target count, the number witnessed, and the number with eligible numeric values. It reports stale source, incomplete, missing target, nonnumeric, or admitted. The caller validates the scene and constructs these inputs. When witness counts come from filtering the requested IDs, Lean proves that each admitted target has its witness and, when required, a numeric one. Whole-scope operations such as exact extrema request complete coverage. A renderer or trusted index providing an independent extremum certificate would supply additional information outside this prefix model.

| Checked statement | Meaning |
| --- | --- |
| `answered_iff` | Every admitted answer uses a matching source, enough witnessed targets and requested numerical values. Global answers require known coverage. Every input meeting those requirements is admitted. |
| `stale_iff`, `absent_iff`, `insufficient_iff`, `nonNumeric_iff` | Exact conditions for each refusal, including precedence. |
| `every_answered_target` | A count formed by filtering target witnesses gives a per-ID consequence for every element of an arbitrary finite request. |
| `absence_requires_evidence`, `maximum_requires_evidence` | Prefix-only readers fail on at least one possible completion. |

The product policy and Lean interpreter share the ordered guards and their expression trees. The lab audits transitive axioms, checks the exported proofs using nanoda, emits JavaScript and compares its full bytes to the product candidate. It checks 2,000 combinations of flags and counts, including the largest safe JavaScript integer. Three one-site changes must invalidate the named theorems. A candidate replay renders 17 native pages and independently checks 577 answers plus four paginated reads, including refused answers, annotations, omissions, ties and revision changes. For a tied maximum the replay checks the exact count, up to eight citations in table order and one callout on the first row that attained the maximum. Upstream page capture, row validation, pointer and keyboard interaction and wording have their own runtime tests.

From a checkout with the pinned Lean 4.36.0 kernel tools, run:

```sh
bash experiments/semiotic-4/verification/communication/check.sh /path/to/semiotic/experiments/semiotic-4/packages/communication/grounding.mjs
```

Use `--write` before the destination path to regenerate the policy after changing its definition. The formal lane checks the actual candidate. Lab certification of the original layout receipt checks the emitted policy against its Lean oracle independently of that earlier runtime revision.
