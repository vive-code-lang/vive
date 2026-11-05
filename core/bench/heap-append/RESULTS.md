# Heap append performance

At 65,536 words, appending equal heaps took 1.033× Rust’s time and 0.313× the previous pop/push composition. A small receiver took 0.834× Rust when both heaps started with exact capacities. A small donor took 2.361× Rust and 2.581× the composed Vive path. Both Vive arms performed two initial backing allocations and one resize in that case.

With a pre-reserved small receiver, Vive avoided the resize but took 1.981× Rust for words and 1.500× Rust for owners. That path keeps the shorter backing, moves the larger tree into it, and rebuilds. Rust resized once in this workload. The whole-lifecycle comparison includes construction, repair, 16 maximum extractions and destruction. It does not isolate the cost of rebuilding or allocation. [Workload definitions](README.md)

| 65,536 elements | Words / composed | Words / Rust | Owners / composed | Owners / Rust |
|---|---:|---:|---:|---:|
| Equal halves | 0.313 | 1.033 | 0.374 | 1.074 |
| Small donor | 2.581 | 2.361 | 1.001 | 1.012 |
| Small receiver | 0.039 | 0.834 | 0.152 | 1.051 |
| Small, pre-reserved receiver | 0.156 | 1.981 | 0.212 | 1.500 |

The implementation is `2906bc6`. The measured source and clients are `d940b2b` and the composed parent is `e77c324`. Both archives built 340 Lake targets and passed the 5,465-declaration audit. The first audit invocation passed the Lean checks and then exited on `--run` because the file has no main function. Running the file directly on both archives exited successfully. [First build invocation](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/heap-append/results/build/initial.jsonl.gz) · [Completed builds and audits](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/heap-append/results/build/final.jsonl.gz)

All 1,536 timings in 384 paired blocks matched original child output. Every timed child had CPU affinity {30} immediately after launch. All 64 allocator rows matched the six recorded counters. The 2,081 child records include 128 timing pilots, source and reference checks, compiler/linker processes and allocation audits. Intervals ranged from 149.38 ms to 4.63 s, with no exclusions. Separate host activity ran on other cores. [Timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/heap-append/results/timings.tsv) · [Inclusive quartiles for all cases](results/ratios.tsv) · [Allocator counts](results/allocations.tsv) · [Environment](results/environment.json) · [Original dispatch](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/heap-append/results/dispatch.jsonl.gz)

The original functional run used the `bd985bc` archive plus the three implementation and fixture files published at `2906bc6`. It retained combined checker output. A separate fail-stop Clang/GCC replay retained 54 successful child processes per compiler, including all 5,264 case inputs, digests, allocator identities and release order, and 51 reference outputs. The native comparator in that fixture orders ordinary move-only records by all their structural fields. [Original and replay custody records](results/custody/)
