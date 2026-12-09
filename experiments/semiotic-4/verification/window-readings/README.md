# What survives reading a windowed chart?

A window of two measurements, 0 and 10, has the same count and mean as a window of 5 and 5. Only the first contains a measurement above 8. A consumer can read every displayed row and still lack the answer. The native line owner already maintains both endpoints while accumulating every supported statistic. Exposing those endpoints lets consumers answer two questions about the contributors to a particular window at a particular revision.

| Checked theorem | What a reader can rely on |
| --- | --- |
| `any_iff` | Comparing the maximum to a threshold answers whether any contributor strictly exceeded it. |
| `all_iff` | Comparing the minimum answers whether every contributor strictly exceeded it. |
| `answers_determine_bounds` | If two summaries give the same answers to both questions at every threshold, their minima and maxima agree. Any exact representation supporting these questions must distinguish different endpoint pairs. This is an information requirement, independent of storage format. |
| `sum_count_insufficient` | No function of sum and count recovers even the yes/no answer at 8 for every two-sample input. |
| `range_cannot_locate_first` | Reversing 0 and 10 preserves the range and mean and changes whether the first sample crossed 8. Identifying a crossing needs order evidence. |
| `records_preserve_first` | Keeping the first sample and subsequent strict record highs with their original positions preserves the first crossing for every threshold. Ties keep the earliest sample. |
| `page_lookup` and `page_visit_bound` | For a materialized array of readings, a page preserves absolute row identity and contains exactly the smaller of the requested limit and the remaining rows. The result covers empty and out-of-range pages. |

The threshold model covers nonempty finite windows of ordered integer ranks. Finite IEEE binary64 values and thresholds have this ordering when expressed in units of the smallest positive subnormal, with both zero encodings identified. Rust admits values, assigns windows, releases held samples, maintains extrema, and serializes evidence. JavaScript validates a captured page and applies the generated endpoint policy. Those implementation steps cross the model boundary. A strict comparison against a committed range also applies to the contributors already present in a partial window. Later commits may change its answer. Overlapping windows share contributors.

## Reproduce

Use the [pinned kernel setup](../lean-environment.md). From the lab experiment directory, `bash verification/window-readings/check.sh` checks eight roots with Lean and nanoda, audits their transitive axioms, and requires three deliberate changes to break the named proofs. Pass the path to the candidate's `packages/communication/window-threshold.mjs` to compare the emitted program byte-for-byte. To regenerate the module, compile `WindowReadings.lean` to `WindowReadings.olean` in a temporary directory, then run `LEAN_PATH=. lean --run Emit.lean` there.

Run `node verification/window-readings/replay.mjs /path/to/semiotic4-static /path/to/communication/answer.mjs` against the candidate. Its oracle enumerates raw contributors for multiple statistics, overlapping and disjoint windows, omissions, boundaries and eviction. It checks citations, strict equality, refusals on historical evidence, and refusal to revalidate a previous answer against a substituted mean. The caller of a standalone semantic page supplies its provenance.

## Cost of rereading a chart

The mounted Rust line/bar owner builds one index on demand. It stores the prepared rows, their evidence, and their absolute neighbors. Warm reads slice the requested rows before computing page statistics or serializing. The two page theorems describe this slice. Differential Rust tests compare it with a fresh scene and check invalidation. Building the geometry, allocation, JSON encoding, JavaScript decoding, and browser paint have their own costs.

Seven independent owners per size ran on Apple Silicon with Node 22, release WASM, and 64 one-row reads per owner. The workload includes output decoding and row identity checks. Times are medians in milliseconds. Run `node benchmarks/reading-pages.mjs /path/to/semiotic_static_wasm.wasm` against each revision.

| Retained rows | First read, base | First read, indexed | Warm read, base | Warm read, indexed |
| ---: | ---: | ---: | ---: | ---: |
| 512 | 0.143 | 0.197 | 0.172 | 0.008 |
| 4,096 | 1.130 | 1.191 | 1.052 | 0.007 |

Base was Semiotic 4 commit `3ac901fd6`. The candidate pays for retained row strings, geometry and links until the next successful edit. Linear memory can reuse pages allocated while opening the chart, so growth in WASM pages alone cannot establish the index's heap size. A chart read only once per update can pay the full build cost every time. The measurements describe this workload on this machine.

## Further questions the counterexamples suggest

- **First crossing at an arbitrary threshold.** A peak and its timestamp still cannot locate an earlier, smaller crossing. The lab proves that strict prefix maxima with source positions are sufficient for the first crossing in a fixed event order. A strictly increasing series can require one record per sample in that representation. Check necessity under a specified query and encoding model, then measure the cost of admitting late events that reorder those records.
- **Coverage across windows.** The global existential question over a union composes by OR, even for overlapping windows. A count of distinct crossings cannot be added across overlapping windows without identity or disjointness evidence. Certify which retained windows cover a requested interval, including gaps and eviction, before reporting a negative answer about the interval.
- **Reading during playback.** The committed window, the last presented data revision, and currently interpolated pixels are distinct observables. The product reports presentation revision for mounted line/bar pages and tests pointer and keyboard readings. A cross-host theorem would need transitions for pause, replacement, restyle, focus, failed presentation and replay, including the identity of each chart generation. Browser and assistive-technology assessment remain necessary.
- **Cost under sustained edits.** Measure alternating writes and reads, large row strings, omissions and repeated viewport changes. Compare a compact navigation-only index against caching full semantic rows. A theorem about build work and retained bytes will need an explicit payload and allocation model.

The information-loss argument follows the possible-completions approach already used in the lab's [chart-answer admission proofs](../communication/README.md). [M4](https://www.vldb.org/pvldb/vol7/p797-jugel.pdf) gives a different preservation target for time-series reduction, the rasterized line under a specified rendering model.
