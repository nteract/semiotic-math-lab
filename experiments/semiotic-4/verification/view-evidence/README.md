# Minimum evidence for a chart or linked arrangement

A case is a possible complete table. A signal is an observation, such as two exact marginal counts, available to the specified reader. An answer can be a tuple of jointly requested results. Only combine views aligned on the same cases and meanings. A chart name alone supplies no facts.

## What the proof establishes

1. A set of signals answers the question exactly when it distinguishes every relevant pair of cases that have different answers. A missed pair is a concrete counterexample. This gives the finite search a test on subsets of signal IDs.
2. For a snapshot, only comparisons involving the current case are required. Its certificate transfers to any case with the same visible readings. A reusable design must pass this test at every case.
3. Every indispensable chart has a private pair. Removing that chart alone would hide a difference that matters. Any minimum-cost solution with strictly cheaper deletions has this property.
4. Private pairs alone establish irredundancy. To establish minimum cost within the allowed catalog, every cheaper admissible arrangement must also have a missed pair. This includes alternatives made entirely of other charts. The same argument applies to counting signals.

The model assumes valid disclosures, the stated scope and the supplied costs. It does not prove reader comprehension, the physical legibility of marks, the generation of possible tables or conformance of a particular search implementation. The pinned runtime receipt is unchanged.

## Publishing an order report

[Publication.lean](Publication.lean) models a fully disclosed ledger of posted orders with exact integer amounts. Each request names a scope, generation and revision. Publication either keeps the previous report or installs the full projection. A stale stamp keeps the previous report even when the numeric revision matches. A current complete report is accepted.

An ID and amount occur in a trace exactly when a corresponding posted order belongs to the group. Each newly published bar carries the requested revision and sums its trace. Splitting a ledger by any Boolean predicate conserves the signed total.

[The replay](replay.mjs) sends both states of the regional ledger through native scatter, line and bar semantics. Lean checks the resulting points, daily totals and regional traces against the source. It also checks the correction and rejection of a delayed response, mixed report, wrong generation and lost zero-dollar gift.

The bridge is trusted to select posted orders, supply the request stamp and translate the tables into Lean. It requires unique order IDs and orders days by first appearance. The proofs assume the supplied prior report. They do not verify browser concurrency, floating-point arithmetic, bridge code or the renderer implementation.

## What survives disclosure and change

[Disclosure.lean](Disclosure.lean) projects a complete group to a total, count and visible subset of inputs. It proves exact membership, conservation of the amount and count, completeness by count, the unit-weight count rule and the mean as an exact numerator and denominator, absent on an empty group. Changing one hidden ID to another can leave every reading unchanged. The ambiguity witness requires a fresh ID and two distinct hidden names. This model assumes the full count is known. It makes no privacy guarantee.

The native replay checks count, fractional mean and untraced totals before and after the refund. Removing Gift from each returned mean trace preserves its sum and loses a contributor. The replay computes this projection itself. The native renderer still requires a complete trace or none. The two means are exactly representable half-integers. General floating-point accumulation remains outside this argument.

Two further results address reusing a plan. Transfer requires an explicit map to previous cases, coverage of the new scope, preservation of the old distinctions and determination of the new answer by the old one. With fixed cases, scope and question, losing an answer is equivalent to collapsing a previously separated pair with different answers. Neither result asserts that a reused plan is still cheapest.

## Recheck

In the lab’s Lean 4.36.0 kernel environment run `bash check.sh` here. This audits 34 theorem roots, rechecks the exported terms in nanoda and requires fourteen mutations to fail their named theorems. Pass the assembled experiment directory as the first argument to include 29 native replay checks. They use the release builds of `semiotic4-static` and `semiotic4-scatter` there.

## Changes in the lead

[Margin.lean](Margin.lean) models a change in a signed difference with exact integer totals. The change equals the left delta less the right delta. A transfer between the two sides changes the signed gap by twice the amount moved. Reversing the comparison preserves its absolute size. Contributor disclosure may vary as long as each total remains complete.

For arbitrary integer totals, a plan limited to individual totals needs all four to recover the swing. A different observation plan can also work if its readings determine those totals. The necessity claim excludes known constraints and other signals such as a directly published difference. The replay compares native bar cells on both ledgers with the JavaScript margins, signed change, magnitude and each single-record delta independently. This checks concrete outputs without proving the bridge, number representation or record identity.

[Attribution.lean](Attribution.lean) asks which record changed its contribution to the displayed totals. On a fixed roster the two contribution vectors per ID suffice. A returned ID is the unique change and two distinct changes force abstention. A transfer of either of two equal shipments produces identical totals, so even complete totals cannot identify the shipment. The replay checks the roster, reconciles the records against native bars and distinguishes the two alternative edits. This result concerns contributions, so an omitted amount and a posted zero both contribute zero. It establishes neither who made a change nor that the supplied roster is complete in the real world.
