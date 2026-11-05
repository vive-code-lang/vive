# Checked word identity on Apple M5 Max

Core `bf55f23a4` and `9dacf97e9` compiled the same source on arm64 macOS. Each of two seeds used 32 balanced before/after pairs per case and clock. The isolated native Lean clock ran 512 iterations per observation with input checking and call-effect analysis outside the clock. It includes the word pass and a count of the comparisons in its output. The complete-export clock includes process startup, checking, all optimization passes and C rendering. [Runner and commands](../../studies/core/range_planning/README.md#checked-word-identity)

Each cell gives the two seeds in order. The pass cost is the median paired difference. Percentages are median paired ratios minus one.

| Checked procedure | Added word-pass time | Word-pass change | Complete C export change |
| --- | ---: | ---: | ---: |
| `record-field` | 0.44 µs / 0.37 µs | +6.7% / +7.5% | -0.2% / +0.9% |
| `png-copy` | 0.43 µs / 0.46 µs | +6.1% / +6.5% | +1.5% / -2.6% |
| `record-copy-join` | 4.30 µs / 4.44 µs | +109.4% / +108.7% | -1.0% / +0.8% |
| `selected-copies` | 3.61 µs / 3.56 µs | +112.7% / +113.3% | -0.2% / -0.3% |
| `av1-header` | 3.63 µs / 3.02 µs | +39.6% / +38.8% | -1.0% / +0.4% |

In `record-copy-join`, the optimizer proves a four-byte field fits after either branch copies the remaining length. Previously the access required a runtime bounds check. The mixed-source control keeps the check. In `selected-copies` and `joined_literals`, the optimizer removes one of two comparisons even when the incoming values differ. The call and loop controls retain their dynamic checks.

The copy-free controls add less than half a microsecond to the word pass. Copy-bearing procedures add 3.02–4.44 µs. Complete C exports took roughly 10–15 ms. No case showed a same-direction export change with a 95% median-ratio interval excluding one in both seeds. The first PNG export cohort resolved a small increase and the second did not reproduce it. These measurements cover individual exports on one host.

The Core build and Lean audit passed. Reference execution matched 4,556 result and region frames, native C matched 13,668 padded frames, and safe Rust matched 624 reader cases. The word-domain unit check exercises 256 four-slot joins against the incoming source values. The 32-case native suite passed for both Vive revisions, Clang C++ and Rust. Across its 27 kernels, 19 emitted C files and 26 Clang objects were byte-identical between revisions. The changed object was the Surface AV1 header reader. [Raw observations, seed 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-word-identity/identity-20261102.json.gz) · [Raw observations, seed 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-word-identity/identity-7112026.json.gz)
