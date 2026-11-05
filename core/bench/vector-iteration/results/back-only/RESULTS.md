# Fixed backward traversal

The published Vec cohort accepted a runtime direction argument. This follow-up fixes the client to backward word traversal in each language and keeps the library, input, construction, hash, remaining-length observation and destruction the same. The fourth control is the exact dynamic Vive binary from the original cohort.

| Words | Fixed Vive / dynamic Vive | Fixed Vive / fixed Rust | Fixed Vive / fixed C++ |
|---|---:|---:|---:|
| 4,096 | 0.730 [0.646, 0.782] | 0.966 [0.939, 1.035] | 1.120 [1.103, 1.216] |
| 65,536 | 0.757 [0.672, 0.782] | 0.851 [0.838, 0.984] | 1.154 [1.123, 1.189] |

The three checked Vive expressions use the public iterator, the raw compact cursor, or the original Vec tail pop. Clang compiled all three entire exported functions to identical 524-byte object text at `-O3 -march=x86-64-v3`. Each executed 1,871,298 guest instructions for one 65,536-word lifecycle. The dynamic Vive binary from the parent study executed 2,559,431 in that mode. Fixed Rust used 1,837,151, and fixed C++ used 1,706,709. The extra public remaining-count field caused no distinct machine instructions in this fixed-back client. [Exact source, generated C and text bytes](sources) · [Instruction profiles](profiles)

The compiler and standard library are frozen at the original `c74817e` release. Only the public Vive arm was timed among its three byte-identical variants. All three passed Reference checks at five small sizes and matched the independent native oracle through 65,536. The paired study comprises two cells, all 24 arm orders per cell, 192 full intervals, 16 pilots and eight allocation audits. Ratios are median elapsed times with descriptive interquartile ranges. Initial CPU affinity was 32 on codex-f89-cpu-0 with sibling 33 reserved. The earlier 1,440-row dynamic cohort remains intact. [Raw intervals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/vector-iteration/results/back-only/timings.tsv) · [Offline reconciliation](reconcile.txt)
