# Core requirement inference and compile time

The B-tree bulk benchmark took 27.62 ms to check with the baseline compiler and 27.65 ms with unified requirements. Both emitted the same C. An earlier implementation took 45 ms because it rebuilt the procedure lookup table for every instruction. The measured implementation builds the table once per program.

## Complete compiler process time

Medians in milliseconds across 12 paired rounds on an Apple M5 Max running macOS 26.7.2 and Lean 4.19.0. Each command starts a fresh process. The final column takes the median of the within-round differences. The fastest checks spend much of their time starting the executable, so sub-millisecond changes are difficult to separate from process timing variation.

| Case | Command | Before (ms) | After (ms) | Paired change (ms) |
|---|---|---:|---:|---:|
| typed-records | check | 9.92 | 9.85 | -0.19 |
| typed-records | export | 10.75 | 10.89 | +0.09 |
| worker-library | check | 10.72 | 10.59 | -0.09 |
| static-dispatch | check | 9.41 | 10.07 | +0.68 |
| static-dispatch | export | 9.94 | 9.78 | -0.29 |
| btree-bulk | check | 27.62 | 27.65 | -0.42 |
| btree-bulk | export | 40.95 | 40.65 | -0.13 |
| png-row | check | 12.14 | 12.02 | -0.08 |
| png-row | export | 14.62 | 14.69 | -0.03 |

The inputs came from `85173c5fb` for both arms. The compiler change is `26cc81fa3`, and `affda3fdc` removes the corresponding stdlib annotations. The four exports were compared byte for byte using both the original and migrated stdlib on the new compiler. The timings end when Core finishes checking or writing C.

## Reproduction

Build `vive` and `nativeC` with the same Lean toolchain at both compiler revisions. Set `VIVE_STDLIB` to the source tree used for each run. Use `vive check FILE` for admission and `nativeC export FILE PROCEDURE vive_probe` for export.

| Case | Input | Export procedure |
|---|---|---|
| typed-records | [owned records](../../../core/examples/owned-records.vive) | `main` |
| worker-library | [mobile buffer client](../../../core/bench/concurrency/mobile-buffer/client.vive) | Admission only |
| static-dispatch | [specialized resource duties](../../../core/bench/static-methods/duties.vive) | `ticket_id` |
| btree-bulk | [B-tree bulk lifecycle](../../cases/stdlib/ordered/std_btree_bulk/lifecycle.vive) | `lifecycle` |
| png-row | [PNG encoder](https://github.com/vive-code-lang/vive/blob/85173c5fb23a8deb6419cf7e00fbfabc52f38984/ports/ffmpeg/png_encode.vive) | `png_encode_row` |

Warm each binary and input once. Alternate the order of the two compilers in each round and reverse the case order on alternating rounds. The suite’s [complete-process clock](../../studies/core/compiler_trials/clock.py) records wall time. [Raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-04-core-requirements/compiler.tsv)
