# Borrowed ordering without LTO

The concrete C binding removed the getter calls in DefraDB's borrowed ordering loop. Clang could resolve the old callback table to named Rust symbols, but the Rust load instructions lived in another object. The old short-name worker made two calls for the outer vectors and five getter calls per matched field. Some distinct getters even linked to the same two-load body. In the fixed linked worker, only byte comparisons remain calls. Rust and C callers still run the same checked Core ordering procedure. [Issue 309](https://github.com/vive-code-lang/vive/issues/309) · [Core source](https://github.com/vive-code-lang/vive/blob/e2935a7ed4f6cb4cda3db9054166d49cebfe7eb5/ports/defradb/index_order_prefix/ordering.vive) · [Member map](https://github.com/vive-code-lang/vive/blob/e2935a7ed4f6cb4cda3db9054166d49cebfe7eb5/ports/defradb/index_order_prefix/members.txt)

The Rust wrapper lends the two root slices. Declared member reads become byte-offset loads inside the C worker. Rust checks the actual field types and selects the constant-stride specialization only when every selected offset and stride matches. Other record layouts use their real Rust offsets. The target compiler supplies standard-library projections. Arbitrary host methods still execute at their original checked reads. Function sections allow the linker to discard unused specializations.

## Runtime

Each cell is median time per ordering decision or public planner call. **Rust** is the prior Rust emitter at `8d184e640`. **Before** is the native callback binding at `6eec98375`. **Fixed** is the member binding at `e2935a7ed`. Both leaf and planner use ordinary C objects and disable LTO for every arm. The fixed worker uses a single comparison for both text settings. The application uses pinned DefraDB `76e33a06a`.

| Workload | Unit | M5 Max Rust | M5 Max before | M5 Max fixed | Xeon Rust | Xeon before | Xeon fixed |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 fields, short | ns | 2.65 | 6.96 | 2.66 | 4.32 | 18.52 | 5.56 |
| 16 fields, short | ns | 16.58 | 44.98 | 15.26 | 27.41 | 107.72 | 26.82 |
| 16 fields, general text | ns | 38.19 | 66.60 | 15.35 | 43.13 | 150.99 | 27.69 |
| 16 fields, mixed direction | ns | 9.67 | 25.56 | 9.51 | 14.04 | 61.80 | 15.47 |
| 16 fields, last rejected | ns | 16.24 | 42.98 | 15.15 | 25.93 | 104.64 | 25.04 |
| 11 fields, short (held out) | ns | 11.74 | 31.28 | 11.13 | 17.73 | 75.38 | 19.18 |
| 23 long names (held out) | ns | 72.62 | 96.12 | 57.45 | 95.11 | 237.16 | 81.59 |
| 64 fields, reverse | ns | 69.48 | 174.60 | 53.87 | 136.54 | 388.52 | 84.03 |
| Planner 2 fields × 1 indexes, cold | µs | 1.05 | 1.05 | 1.04 | 1.44 | 1.42 | 1.35 |
| Planner 2 fields × 1 indexes, warm | µs | 0.55 | 0.55 | 0.53 | 0.69 | 0.68 | 0.67 |
| Planner 16 fields × 1 indexes, cold | µs | 3.16 | 3.20 | 3.22 | 7.08 | 7.16 | 7.07 |
| Planner 16 fields × 1 indexes, warm | µs | 2.04 | 2.07 | 2.00 | 3.14 | 3.16 | 2.98 |
| Planner 16 fields × 4 indexes, cold | µs | 4.18 | 4.28 | 4.13 | 9.13 | 9.35 | 9.14 |
| Planner 16 fields × 4 indexes, warm | µs | 2.09 | 2.09 | 2.03 | 3.34 | 3.22 | 3.10 |
| Planner 16 fields × 32 indexes, cold | µs | 13.33 | 14.26 | 13.30 | 26.47 | 29.76 | 26.64 |
| Planner 16 fields × 32 indexes, warm | µs | 2.29 | 2.34 | 2.30 | 3.61 | 3.67 | 3.64 |
| Planner 11 fields × 13 indexes, cold | µs | 5.22 | 5.42 | 5.12 | 11.21 | 12.10 | 11.38 |
| Planner 11 fields × 13 indexes, warm | µs | 1.60 | 1.58 | 1.57 | 2.03 | 2.07 | 2.00 |
| Planner 24 fields × 17 indexes, cold | µs | 11.55 | 11.89 | 11.49 | 24.62 | 24.83 | 24.53 |
| Planner 24 fields × 17 indexes, warm | µs | 2.75 | 2.79 | 2.77 | 4.83 | 4.85 | 4.95 |

On stock Xeon Clang the two-field decision still takes 1.24 ns more than the prior Rust emitter. The mixed-direction and held-out 11-field decisions take 1.43 and 1.45 ns more.

The 13-index held-out planner selects the last index. The 17-index held-out planner selects index 5. The cold case builds a planner per call and the warm case reuses one. All three implementations returned the expected chosen index. The separate allocator build counted exactly the same calls and bytes in all twelve planner configurations on each host. A cold 32-index plan made 701 allocation calls requesting 36,672 bytes, and a warm plan made 81 requesting 6,130 bytes.

The ordering harness uses actual Rust-owned strings and nested vectors. It also exercises three-field inputs with 17 name lengths from 3 through 4,096 bytes, with equal names and first- or last-byte differences. The 23-field case includes 79- and 80-byte names containing NUL. Independent expected results passed on 251,199 ordering inputs for both text settings. On each architecture the same inputs also passed with the standard-library projection flags omitted, exercising the Rust callback fallback. The query and DB integration suites passed 713 tests. The Core integration also exercised nested records with padding, a 16-bit enum, observable getters, and distinct refusal payloads.

## Toolchain control

The M5 leaf paired Clang 22.1.8 with rustc 1.96.0 (LLVM 22.1.2). The Xeon Platinum 8573C used Clang 18.1.3 with rustc 1.88.0 (LLVM 20.1.5). In a separate Xeon run with Clang 20.1.8 and the same Rust compiler, 16 short fields took 27.74, 106.78, 25.17 ns in Rust, before and fixed order. The C objects for this control were built against the Xeon's libc headers and run on that Xeon. The application builds used rustc 1.99.1, Apple Clang 21 on M5 and Clang 18 on Xeon.

## Rebuild time

Elapsed seconds for a warm Cargo release build of the query example. The edit changes one LIMIT action from 2 to 3. Rust recompiles its generated module in the prior arm. In the native arms the generated interface stays identical and Cargo rebuilds the C worker and relinks the consumer. The edit and restore are single observations per arm.

| Build | M5 Max Rust | M5 Max before | M5 Max fixed | Xeon Rust | Xeon before | Xeon fixed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Unchanged | 0.28 | 0.30 | 0.29 | 0.33 | 0.34 | 0.33 |
| Edit LIMIT | 28.81 | 28.10 | 27.63 | 46.38 | 46.12 | 45.94 |
| Restore LIMIT | 28.17 | 27.69 | 28.43 | 45.85 | 46.26 | 46.31 |

## Replay

Restore `core-rust-projections` using `python3 scripts/artifacts.py restore core-rust-projections --from release`. Run the commands below in a scratch copy of the restored `raw` directory. The archive includes the emitted worker sources, both Rust harnesses, compiler versions, assembly, individual samples and allocation counts. [Release asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-rust-projections-309-20261106.tar.gz)

```sh
sh leaf/build.sh
python3 leaf/clock.py
python3 leaf/lengths.py
```

Select the recorded Clang with `CC`. The leaf clock interleaves all three variants in twenty randomized blocks across two seeds. The public planner uses sixteen randomized blocks and 1,000 calls per sample. Allocation counts come from a separate binary running 40 calls.

For the application, run each Vive revision's default `ports/defradb/port.py UPSTREAM OUTPUT` against the pinned upstream. Name the outputs `plan-legacy`, `plan-base` and `plan-ship` next to the scripts in `raw/planner`. Copy both Rust example sources into each checkout’s `crates/query/examples`. Set `PROBE_CARGO` to the Cargo command for rustc 1.99.1 and use the matching Clang for that host. Run `python3 planner-build.py`, `python3 clock-plans.py` and `python3 rebuild.py`. The build and edit scripts use a separate Cargo target directory per revision and explicitly set `CARGO_PROFILE_RELEASE_LTO=off`.
