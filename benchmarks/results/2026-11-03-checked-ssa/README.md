# Core scalar SSA cutover on Apple M5 Max

The checked SSA compiler preserved all 3,275 successful gap proofs and produced byte-identical Clang objects for all 27 native benchmark kernels. PNG row export took 7.3% and 9.9% longer across the two runs. It was the only complete export whose paired 95% interval excluded parity in the same direction on both seeds. [Baseline](https://github.com/vive-code-lang/vive/commit/b23d8d2d2d66782557582a8532f378065af6b505) · [SSA compiler](https://github.com/vive-code-lang/vive/commit/72a4308f28988c7e64fe4ad9d4c621d3e26853e1)

## Compile time

Each cell gives the baseline and SSA medians for the isolated clock, followed by the paired change in complete C export and its 95% interval. Each seed has 32 balanced before/after pairs. The isolated clock runs 512 iterations per observation in a native Lean executable. Its baseline runs the word optimizer on an admitted procedure. Its SSA arm reconstructs one checked SSA body from the procedure’s coalesced frame and runs the word optimizer. The complete-export clock starts a fresh public `nativeC` process on the original source. It includes source loading, admission, optimization and rendering. [Benchmark instructions](../../studies/core/range_planning/README.md) · [Seed 20261102](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-checked-ssa/ssa-20261102.json.gz) · [Seed 7112026](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-checked-ssa/ssa-7112026.json.gz)

| Workload | Seed 20261102 | Seed 7112026 |
| --- | --- | --- |
| record-field | 5.3 → 23.4 µs<br>-1.5% [-3.9%, -0.1%] | 5.4 → 23.7 µs<br>-0.5% [-3.9%, +5.1%] |
| png-copy | 7.7 → 22.5 µs<br>+7.3% [+4.2%, +10.9%] | 9.1 → 27.4 µs<br>+9.9% [+7.1%, +13.5%] |
| record-copy-join | 8.4 → 30.3 µs<br>-0.5% [-3.6%, +4.4%] | 8.4 → 30.0 µs<br>-0.3% [-5.7%, +3.1%] |
| selected-copies | 6.8 → 27.3 µs<br>-2.9% [-5.5%, +4.4%] | 6.8 → 27.3 µs<br>+1.7% [-0.5%, +4.5%] |
| av1-header | 11.1 → 28.2 µs<br>-4.3% [-8.2%, +0.5%] | 11.3 → 28.6 µs<br>-5.1% [-8.4%, +1.2%] |
| copied-call | 3.1 → 12.7 µs<br>+0.3% [-6.9%, +6.0%] | 3.2 → 12.8 µs<br>+1.0% [-4.0%, +5.3%] |
| loop-snapshot | 5.3 → 19.8 µs<br>-3.6% [-6.4%, -2.3%] | 5.3 → 20.0 µs<br>-1.2% [-5.5%, +2.3%] |
| limited-loop | 15.7 → 45.7 µs<br>-1.5% [-3.5%, +3.5%] | 15.7 → 44.9 µs<br>-1.3% [-5.1%, +2.8%] |
| sha256-compress | 55.0 → 397.4 µs<br>+3.5% [-1.8%, +9.6%] | 55.0 → 400.0 µs<br>+0.1% [-2.6%, +3.1%] |

The SHA-256 compression loop carries eight evolving state words. Reconstruction and word optimization took 397–400 µs, up from 55 µs. Its complete export is `sha256_update`. Both export intervals included parity. Reusing preserved call arguments reduced the isolated copied-call time from 26.8 µs in the initial implementation to 12.7–12.8 µs at the qualified revision. The baseline took 3.1–3.2 µs in the final runs.

## PNG admission

The PNG source admits 21 procedures with 469 instructions. Exporting `png_encode_row` reaches 10 procedures with 198 instructions. A native observer times the same loader, declaration builder, checker and C exporter in one warm process. It performs 16 exports per observation and uses 32 balanced pairs per seed. The table gives median microseconds per export. [Observer](ExportClock.lean) · [Raw observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-checked-ssa/png-export-stages.json.gz)

| Stage | Baseline → SSA, seed 20261102 | Baseline → SSA, seed 7112026 |
| --- | ---: | ---: |
| Load source | 229 → 238 µs | 241 → 260 µs |
| Build frontend declarations | 498 → 510 µs | 505 → 531 µs |
| Check the linked graph | 859 → 2,086 µs | 880 → 2,157 µs |
| Optimize and render the C export | 1,311 → 1,523 µs | 1,344 → 1,598 µs |

Checking the linked graph accounts for the largest increase, 1.23–1.28 ms per warm export. Both revisions rendered 14,232 bytes of C for this entry. The stage clock includes the checker and SSA construction together. Procedure-level measurements inside admission would separate the cost of building definitions, block arguments and the frame allocation.

## Decisions and execution

- The same 547 of 565 inputs loaded on both revisions. The observer printed one row per byte access with its input, procedure, source PC and gap decision. All 17,388 rows, including 3,275 proved accesses, matched byte for byte. Inputs came from the checked optimizer fixture, the remaining-bounds controls, the benchmark cases and the ports. [Observer](Coverage.lean) · [Complete ledger](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-checked-ssa/access-sites.tsv.gz)
- All 32 workload shapes passed against the baseline, SSA, Clang C++ and Rust. Seven generated C files changed. All 27 distinct Clang kernel objects were byte-identical on the M5 Max.
- The checked optimizer integration matched 4,727 reference frames, 14,181 native C frames with region and canary checks, and 795 safe Rust reads on macOS arm64 and Linux x86-64. Both hosts built Core and audited 8,951 public Lean theorem declarations. The Linux reverse-map fixture passed GCC 13.3 ASan/UBSan on native and portable-endian paths. The owning Rust Queue/Pair fixture dropped five values exactly once.
- On macOS, 391 Surface cases passed Core admission, reference execution and native C at `-O0` and `-O2`, with edit and mutation controls. The 26 Surface exports passed 393 reference and 393 Rust calls. The Core conformance report covers 226 positive and rejection fixtures, 23 bounded oracle inputs, 47 native storage programs and four Rust-host inputs. [Conformance report](../../../docs/spec/results/conformance.json)
