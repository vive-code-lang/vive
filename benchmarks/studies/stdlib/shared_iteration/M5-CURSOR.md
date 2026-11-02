# Shared HashMap cursors on Apple M5 Max

The grouped cursor took 0.608–0.620× the checked scanner's time on the dense map and 0.906–0.908× on the sparse map. The corresponding Xeon ratios were 0.624–0.625× dense and 1.107–1.126× sparse. The sparse input favored different cursor implementations on the two machines. A density cutoff alone would give up the grouped cursor’s M5 advantage on this workload. Both machines used the same integrated stdlib source and the same checked one-procedure change. [Xeon measurements](RESULTS.md) · [Checked cursor control](map-scan.patch)

Each child constructs a map of 65,536 words, traverses it sixteen times, and destroys it. The sparse geometry reserves eight times the input size and erases three quarters of the entries before traversing. All five arms use four complete lifecycles per measured child. Each seed has fifteen balanced blocks per geometry, for 300 measured children, 1,200 complete timed lifecycles and twenty one-call output checks. The timings exclude process startup and include collection construction, removal and destruction. The source was run through the published launcher at `857056d06` with prebuilt products on Apple Clang 21 and Rust 1.96.

| Layout | Seed | Grouped ms/history | Checked scanner ms/history | Grouped/scanner | Paired median 95% interval |
| --- | ---: | ---: | ---: | ---: | ---: |
| Dense | 34173 | 1.647 | 2.846 | 0.608 | 0.553–0.629 |
| Sparse | 34173 | 2.342 | 2.531 | 0.906 | 0.858–0.971 |
| Dense | 81257 | 1.551 | 2.493 | 0.620 | 0.587–0.652 |
| Sparse | 81257 | 2.337 | 2.447 | 0.908 | 0.870–0.987 |

The ratio pairs the two arms within each block. A ratio below one favors the grouped cursor. The raw reports also contain the ordinary checked scan, Rust HashMap and Clang C++ unordered_map controls. [Apple M5 observations](map-cursor-m5.json.gz)

The stdlib cursor selection is tracked separately from Core tail-scan lowering. [Cursor selection issue](https://github.com/vive-code-lang/vive/issues/249)
