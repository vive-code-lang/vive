# Linking Vive policies into Rust query nodes

Making the checked Vive policy visible to the Rust linker reduced median complete-node time by 10.5–11.7% for an offset page and 11.5–12.2% for an exhausted offset. This comparison changes the C archive from native objects to full LLVM bitcode within the same Rust linker-plugin build. Every query returned the expected rows, digest and page metadata. The four allocation counters agreed across all five builds in all 24 cases and phases.

The offset page skips 2,048 rows and returns 64. The exhausted offset consumes all 4,096 eligible child rows and returns none. Both exercise the limit decision repeatedly in the real DefraDB node implementation. Median wall time per complete invocation is in microseconds.

| Query and phase | Scalar Rust | Native | Plugin scalar Rust | Plugin native | Plugin bitcode | Bitcode/native paired ratio [Q1, Q3] |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Offset page, fresh | 37.50 | 45.18 | 37.14 | 42.55 | 37.68 | 0.883 [0.868, 0.906] |
| Offset page, initialized | 37.36 | 42.80 | 37.07 | 41.91 | 37.54 | 0.895 [0.881, 0.914] |
| Exhausted offset, fresh | 54.43 | 65.28 | 52.41 | 63.12 | 55.66 | 0.885 [0.865, 0.893] |
| Exhausted offset, initialized | 53.31 | 65.07 | 52.19 | 62.84 | 55.10 | 0.878 [0.871, 0.897] |

Compared directly with generated scalar Rust under the same plugin settings, bitcode took 1.3% and 0.9% longer for offset pages, with both interquartile ranges crossing parity. Exhausted offsets took 5.9% and 4.1% longer, with both interquartile ranges above parity. This comparison was added after the primary results. Across the full 24 cells, bitcode/native had 16 wall-time interquartile ranges below one and eight spanning one. The tables give wall and process CPU time, ratios and paired deltas for every cell. Quartiles describe the observed blocks. [Absolute timings](absolute.tsv) · [Paired comparisons](paired.tsv)

## What ran

Rust DefraDB was pinned to `76e33a06a85d4e5108a59f2aac92070df70e51de`. The Vive policy and runtime sources were pinned to `6ca5741a530398ca8a9eb0b1668fdb07a8c63f29`. Each arm compiled the same query-node fixture. The scalar arms used the generated Rust policy. The native arms used the same checked C exports and Rust binding with its scalar fallback. All five linked with LLD 23.1.1 and used rustc 1.99.1, release optimization, overflow checks, fat LTO and one codegen unit. Clang 18.1.3 compiled the C units at `-O2`. The plugin-native and plugin-bitcode arms used the same explicit Rust/linker flags. Only the latter passed `-flto=full` when compiling the C objects. Its link log records a target-vendor spelling difference between Clang and rustc. [Fixture and measurement boundaries](../node.rs) · [Checked policy](../../../native_query/borrowed.vive) · [Rust binding](../../../native_query/binding.rs) · [rustc linker-plugin LTO](https://doc.rust-lang.org/stable/rustc/linker-plugin-lto.html)

The build receipts identify the frontend executable paths and retain their emitted code. The original nativeC and nativeRust executable build identities were not established by this cohort. Thirty-nine materialization and build records cover the shared 17,670-byte node fixture, generated policies and 20 Cargo products across the five arms.

Each of 12 query shapes ran from both fresh and already initialized nodes. The fresh interval includes initialization. Both intervals include node consumption, result digest and destruction. Fixture creation is outside both intervals. The trace, allocation and timing binaries were separate. The 360 one-repetition checks covered all five arms, including expected child polls, complete rows and page info. The 3,600 measured processes matched the independently computed repeated outcomes, batch counts, row counts and digests.

There were 30 paired five-arm blocks per cell. Three randomized Williams cycles balanced every position and each directed neighbor six times per cell. Ratios and deltas are computed inside each block before taking their median. The repetitions came from the previous pilot on CPU 64. All timed children reported CPU 68. There was no explicit process-local warmup, and 204 processes accumulated less than 10 ms inside the timed intervals.

A separate job allowed CPUs 64–71 for one recorded 3.886-second window. A literal UTC comparison places 41 measured process lifetimes in nine matched groups of block 9 within or across that window. These are candidate intersections. There is no retained bound on synchronization between the external API clock and the host wall clock, no observation of the other job’s core placement, and no wall-clock endpoints for the inner timed intervals. Short unpinned review helpers also ran on the host. All rows were retained.

## What changed in the actual workers

For each arm, the separate named companion and measured executable had identical complete text sections at the same addresses. Both ordinary native workers contain one GOT-indirect transfer to the corresponding policy export. Both plugin-native workers contain one direct transfer. The plugin-bitcode workers contain no such transfer, and the standalone exports disappear from that binary. Other calls remain. These are static sites in the actual LimitNode and CursorNode workers. This experiment measured complete query nodes on a constructed child fixture. The later stored-query study measured these five link arms through the public HTTP API. [Stored-query results](../stored-link-results/README.md)
