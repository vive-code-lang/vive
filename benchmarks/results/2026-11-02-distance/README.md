# Unsigned distance planning on Apple M5 Max

We compared Core `eb2bbd954` with `a27aada4f` on the same inputs. Each seed used 32 balanced pairs per clock. The isolated native Lean clock loads and checks the program before timing 512 calls to `Remaining.analyze` per observation. Complete C export includes startup, checking, optimization and rendering. The two compiler binaries ran from matching directory layouts. [Study and commands](../../studies/core/range_planning/README.md#unsigned-distance-analysis)

The isolated planner took about 65% less time on the tagged record and 11% less on the PNG copy helper. Proving the additional margin case cost about 8 µs per procedure and changed the emitted arm64 instructions. All three complete-export comparisons remained unresolved across the two seeds.

The two medians in each arm column correspond to seeds 20261102 and 7112026. Ratios are medians of paired candidate/baseline observations, with 95% sign-test intervals. Lower ratios are faster.

| Input | Clock | Baseline A / B | Candidate A / B | Ratio A [95%] | Ratio B [95%] |
|---|---|---:|---:|---:|---:|
| record-field | Pass, µs | 26.74 / 26.97 | 9.41 / 9.52 | 0.351 [0.349, 0.355] | 0.353 [0.350, 0.356] |
| record-field | Export, ms | 10.34 / 10.22 | 10.03 / 10.25 | 0.996 [0.950, 1.025] | 0.980 [0.948, 1.038] |
| record-margin | Pass, µs | 0.71 / 0.72 | 8.69 / 8.72 | 12.197 [11.878, 12.295] | 12.000 [11.753, 12.171] |
| record-margin | Export, ms | 10.14 / 10.32 | 10.10 / 10.33 | 0.996 [0.975, 1.034] | 0.989 [0.964, 1.020] |
| png-copy | Pass, µs | 13.83 / 14.06 | 12.39 / 12.51 | 0.892 [0.883, 0.898] | 0.884 [0.878, 0.901] |
| png-copy | Export, ms | 14.17 / 13.67 | 13.79 / 13.86 | 0.988 [0.940, 1.050] | 1.000 [0.967, 1.028] |

The tagged record has three field widths at one cursor. The baseline retained three certificates and the candidate retained one. The margin fixture adds an optimization the baseline skipped. At the join the cursor has eight guaranteed bytes, and advancing four leaves enough for a four-byte read. The eight-byte alternative retains its refusal edge. The PNG pass clock covers the existing copy helper and the export clock covers the complete public row entry.

The full Core build and Lean audit passed. Reference execution, native C, and safe Rust checks covered the new record decisions, and the remaining-length C checks exercised 5,172 return, output, region and canary combinations including the real PNG copy helper.

The maintained 32-case native suite checked both Vive revisions, Clang C++ and Rust. Of its 27 kernels, 27 had byte-identical emitted C and 27 had byte-identical Clang objects between Vive revisions. [Native comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-distance/native-comparison.tsv) · [Raw compiler observations A](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-distance/distance-20261102.json.gz) · [Raw compiler observations B](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-distance/distance-7112026.json.gz)
