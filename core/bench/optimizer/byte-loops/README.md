# Bounds for byte loops

The range analysis used for word storage also tracks byte views. A dominating unsigned comparison can prove a one-byte load or store is inside the current view. If the proof needs the caller’s exclusive limit, the compiler can test that limit against the view length once and run the checked loop on the other branch. The short-buffer branch still performs earlier writes and reports refusal at the original instruction. An in-bounds store of a value above 255 also refuses.

The analysis runs by default. It discovers comparisons and uses of the same index in the checked control-flow graph. Writing the index invalidates that fact. Byte stores change the referenced memory while preserving the view’s bounds. Loads into the index force a new proof before the next access. Multi-byte fields keep their width-specific checks. The proof connects the emitted index-test decision to the value machine’s actual load and store steps, including the byte written to the region. [Range analysis](../../../Vive/Core/Range/Select.lean) · [Interpreter proofs](../../../Vive/Core/RangeReference.lean)

Run `python3 core/bench/optimizer/byte-loops/check.py --cc clang` with the Core Lean toolchain on `PATH`. It checks forward and backward fills of encoded integers, plus single-byte reads and writes against the Core machine and an independent byte model. Each native input is placed at both ends of a page between inaccessible pages. The cases include unsigned extremes, short buffers, invalid byte values, a changed loop index, the return status and the full post-call buffer.

## Measured code

The MD5 initializer checks for 88 bytes, writes 24 bytes of state, then clears the next 64 through a private counted loop. Clang 18 previously emitted a call to `memset` with a dynamically clamped count. After the range proof it emits fixed stores and the entry shrinks from 135 to 113 bytes. GCC already produced identical executable code for the two MD5 versions.

Full-buffer medians in nanoseconds per call across three entry placements are shown below.

| Toolchain | Parent Vive | New Vive | Rust | C++ | Paired new/parent |
| --- | ---: | ---: | ---: | ---: | ---: |
| Clang 18.1.3 | 6.01–6.25 | 3.35–3.36 | 4.38–4.39 | 3.74–4.06 | 0.538–0.558 |
| GCC 13.3.0 | 4.11–4.13 | 4.12–4.13 | 4.43–4.46 | 3.93–3.95 | 0.999–1.000 |

Across WAV, PNG and MD5, 15 paired interquartile ranges fell below one, 50 spanned one and one fell above. The latter was Clang on truncated MD5 input at entry offset 16, up 0.21 ns from 2.58 to 2.80 ns per call. Full PNG remained slower than both language controls. The WAV executable code was identical across the two Vive versions for both compilers. The tables include all 66 toolchain, shape and placement cells. [Native results](cells.tsv) · [Compiler latency](compile-cells.tsv)

The parent was `da0bb4f6134b25decc21a6896ae0959d6ea1ca79`. The native cohort ran the same public ABI and 131,072 calls per measurement. Each cell ran all 24 four-arm orders twice with matching digests. CPU 68 was declared for the 12,672 native observations and 912 compiler observations. Other work ran on the shared host. Many native intervals were below one millisecond. All four arms had the same entry address modulo 64. Parent and candidate absolute entry addresses also matched. Rust 1.88.0 used the same x86-64-v3 target as C and C++. The geometric mean of the 19 per-case median paired compiler wall-time ratios was 1.0113. These are direct-export timings.

The measured compiler preceded a cleanup of the shared proof helper. The later compiler regenerated identical C for all six measured compiler/export combinations. Release preparation reproduced all 1,480 compile/export responses from that later compiler. Against the parent, 25 successful emissions changed and all rejections matched. Both compiler versions passed the RFC MD5 vectors, 671 stream splits, 35 seeded streams, eight refusals, five FFmpeg FLAC checksums and 4,559 PNG row calls. Each compiler/toolchain combination also matched 18,721 independent lexicographic comparisons through the DefraDB unique-index export. [Timing harness](../literal-bytes/timing/measure.py)
