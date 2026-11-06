# Rust callers through native Core

The comparison uses the Rust emitter at [the prior revision](https://github.com/vive-code-lang/vive/commit/8d184e640904e95af4803477198ef1a2f0d9a2ce) and the [integrated native binding](https://github.com/vive-code-lang/vive/commit/ecc7f8a2213162ea53d84553595a6bb1568e8e24). Both ports use the same [DefraDB revision](https://github.com/sourcenetwork/defradb.rs/commit/76e33a06a85d4e5108a59f2aac92070df70e51de). The new byte ports take the input slice directly. The ordering port lends its actual Rust records and strings through named accessors. All 26 Rust interfaces and all 26 optimized C objects matched byte-for-byte after the final cleanup on each architecture.

The [borrowed ordering follow-up](projections/README.md) measures field projections and the public planner with LTO disabled on both architectures.

## Runtime

Each cell is median time per call or complete plan. Lower is faster. The byte and LIMIT rows run without LTO. The 16-field record rows use the concrete host binding. The short-text setting applies except where the row says general text.

| Workload | Unit | M5 prior | M5 binding | Xeon prior | Xeon binding |
|---|---|---:|---:|---:|---:|
| Priority varint, 1 byte | ns | 0.933 | 0.934 | 1.719 | 1.717 |
| Priority varint, 3 bytes | ns | 0.936 | 0.940 | 2.537 | 2.008 |
| Priority varint, 10 bytes | ns | 2.258 | 2.175 | 6.937 | 5.189 |
| Scalar LIMIT decision | ns | 0.546 | 0.700 | 0.858 | 1.717 |
| Borrowed sum, 128 B | ns | 2.256 | 2.105 | 9.441 | 6.306 |
| Borrowed sum, 1 KiB | ns | 12.015 | 6.654 | 73.661 | 36.611 |
| Borrowed sum, 4 KiB | ns | 54.507 | 31.142 | 295.474 | 146.099 |
| Rust record ordering, 16 fields, no LTO | ns | 16.36 | 44.05 | 28.04 | 108.56 |
| Rust record ordering, 16 fields, ThinLTO | ns | 16.46 | 21.02 | 27.25 | 69.33 |
| Rust record ordering, 16 fields, ThinLTO, general text | ns | 36.16 | 35.20 | 42.78 | 89.65 |
| Public planner, 2 fields, 1 index, cold | µs | 1.121 | 1.109 | 1.213 | 1.197 |
| Public planner, 2 fields, 1 index, warm | µs | 0.551 | 0.554 | 0.607 | 0.612 |
| Public planner, 16 fields, 1 index, cold | µs | 3.342 | 3.390 | 6.364 | 6.513 |
| Public planner, 16 fields, 1 index, warm | µs | 2.078 | 2.158 | 2.671 | 2.814 |
| Public planner, 16 fields, 4 indexes, cold | µs | 4.244 | 4.319 | 8.120 | 8.498 |
| Public planner, 16 fields, 4 indexes, warm | µs | 2.141 | 2.209 | 2.854 | 2.890 |
| Public planner, 16 fields, 32 indexes, cold | µs | 13.066 | 14.180 | 23.750 | 27.394 |
| Public planner, 16 fields, 32 indexes, warm | µs | 2.322 | 2.222 | 3.089 | 3.162 |

The 4 KiB sum took 43% less time on M5 and 51% less on Xeon. On the same machines an out-of-line scalar LIMIT call cost 0.15 ns and 0.86 ns more. Rust record projections still cost time when field getters survive linking. ThinLTO brought the general-text M5 comparison to parity. The short-text Xeon comparison still took 2.54 times as long with ThinLTO. These host policies exercise the same Vive algorithm.

The cold planner constructs a fresh planner for each call. The warm case reuses it. The 32-index case selects the last candidate. Its cold time rose 8.5% on M5 and 15.3% on Xeon. Allocation counts and allocated bytes matched in all eight planner cases on both machines. In the cold 32-index case the allocator recorded 28,040 allocations and 1,466,880 bytes for 40 plans in each arm.

## Rebuilding an edited helper

With dependencies and release outputs warm, we changed the emitted action literal in the Core LIMIT helper, rebuilt the real Rust query example, then restored the original literal and rebuilt. Only the generated implementation file changed on each side. These clocks start at Cargo invocation and include native compilation and final linking as applicable. They exclude Core source export.

| Cargo release build | Unit | M5 prior | M5 binding | Xeon prior | Xeon binding |
|---|---|---:|---:|---:|---:|
| No edit | s | 0.27 | 0.29 | 0.32 | 0.32 |
| Edit helper | s | 28.55 | 28.68 | 49.74 | 49.87 |
| Restore helper | s | 29.25 | 28.90 | 49.37 | 49.57 |

The edit and restoration are individual observations. The differences were under half a second on each host.

## Reproduction

The leaf probes used 24 randomized blocks, the host probes used eight, and the public planner used 16 paired blocks of 1,000 plans per observation. The latter used Cargo release with rustc 1.99.1 on both hosts, Rust LTO enabled and ordinary C objects. The M5 leaf and host clocks used Clang 22.1.8 and rustc 1.96.0. The Xeon Platinum 8573C clocks used Clang 18.1.3 and rustc 1.88.0. The public planner used Apple Clang 21 on M5 and Clang 18 on Xeon.

Restore the [samples, source inputs and tool versions](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-rust-bindings-20261106.tar.gz) with `python3 scripts/artifacts.py restore core-rust-bindings --from release`. From a copy of the restored `raw` directory, run `TARGET_CPU=apple-m5 CC=clang python3 leaf/measure.py` or select `sapphirerapids` for Xeon. Run `python3 host/clock-macos.py` or `python3 host/clock-linux.py` for the concrete-host comparison.

For the public planner, apply each revision’s `ports/defradb/port.py` to the pinned upstream checkout. Copy both Rust examples from `raw/planner` to each checkout’s `crates/query/examples`. Build with `cargo +1.99.1 build --release --locked -p query --example plan_ordering --example plan_ordering_alloc`. Place the binaries next to `clock-planner.py` as `public-old`, `alloc-old`, `public-new` and `alloc-new`, then run that script.
