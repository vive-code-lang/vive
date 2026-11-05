# Consuming a Vec from both ends

At 65,536 words the Vive lifecycle took 0.819× Rust’s time when consuming from the front and 1.107× when consuming from the back. Alternating the two ends took 0.878×. With separately owned two-word payloads the three ratios were 0.954×, 0.999× and 1.003×. The workload includes filling the vector, hashing the observed values, reporting remaining length and destroying all owners and storage.

| Elements | Consume pattern | Vive/Rust [Q1, Q3] | Vive/C++ |
|---|---|---:|---:|
| Words | Front | 0.819 [0.804, 0.848] | 1.121 |
| Words | Back | 1.107 [1.091, 1.131] | 1.331 |
| Words | Alternate | 0.878 [0.860, 0.897] | 1.201 |
| Words | Alternate one quarter, drop | 0.865 [0.828, 0.984] | 1.434 |
| Words | Alternate one quarter, recover and pop | 0.963 [0.930, 1.015] | 1.172 |
| Owners | Front | 0.954 [0.950, 0.977] | 0.910 |
| Owners | Back | 0.999 [0.976, 1.005] | 0.877 |
| Owners | Alternate | 1.003 [0.984, 1.011] | 0.907 |
| Owners | Alternate one quarter, drop | 0.974 [0.943, 0.992] | 0.877 |
| Owners | Alternate one quarter, recover and pop | 0.980 [0.966, 0.996] | 0.906 |

The ratios are medians across 24 paired blocks per cell. All ten word cells across the two sizes took longer than C++. All ten owning cells took less time than C++. Word back-only also took 1.189× Rust at 4,096. The two endpoint histories have different compiler code paths in all three languages. [All sizes, modes and quartiles](ratios.tsv)

## Controls and ownership

The Rust 1.88 arm uses the standard Vec consuming iterator. In recovery mode it collects the remaining iterator into a Vec, then pops it. The Clang 18.1.3 C++ arm moves from the endpoints of one reserved vector. In recovery mode it moves the remaining interval to the beginning when needed, resizes the vector, then pops. Vive recovers the original allocation and capacity, carrying through front holes when necessary. Destruction order of unseen disposable payloads follows each implementation. Every owning arm allocates and frees exactly one separate 16-byte payload per element. The allocation audits and independent digest retain all observations. There is no previous Vive arm with this double-ended API. [Allocation counts](allocations.tsv)

The measured compiler, stdlib, clients and Clang/Rust control sources are frozen at `c74817e`. All 20 cells used the six arm orders four times each on CPU 32 of codex-f89-cpu-0, with SMT sibling 33 reserved. Two pilots per arm used common repetitions and a 360 ms target. All 1,440 full intervals, including 423 below target, are present. They ranged from 267.683 to 639.546 ms. Both sizes passed Reference and native digest checks before timing. Preparation and timing have separate clocks. The earlier Rust 1.95 preparation serves only as a toolchain preflight. [Product map](timed-paths.tsv) · [Raw intervals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/vector-iteration/results/timings.tsv) · [Reconciliation](reconcile.txt)

The native ownership test compares allocation tokens, two payload words and disposal order with an independent list model. On both the timed compiler and integrated `09780e9`, Clang and GCC fail-stop each passed 726 public Vec histories, 2,602 mixed compaction histories, 103 Reference outcomes and three checker rejections. The combined compiler emitted byte-identical C for both timed clients and 14 previous programs. Its 5,573-declaration audit and explicit endpoint history proof apply to that source revision. The timing stays with the original compiler. [Custody journals and generated-C comparisons](custody) · [Endpoint proof](../Endpoints.lean)

Run `python3 core/bench/vector-iteration/results/reconcile.py` to check every original launch, output, oracle digest, allocation component, pilot repetition count, order and paired quartile without rerunning native code.

## Instruction counts

A single untimed Callgrind run of each original word binary at 65,536 elements counted guest instructions within the exported lifecycle. Front-only versus back-only used 2,493,895 versus 2,559,431 in Vive, 2,820,200 versus 1,837,174 in Rust, and 2,001,667 versus 1,772,285 in C++. Rust’s back-only lifecycle executed 983,026 fewer instructions than its front-only one. Vive’s executed 65,536 more. These totals motivate comparing the two generated loops and do not measure cycles or isolate the iterator body. [Profile commands and raw counts](profile)

The [fixed-back control](back-only/RESULTS.md) compares the original dynamic Vive binary with statically backward clients in all three languages. On this workload Clang emits identical code for the public iterator, raw cursor and ordinary Vec pop.
