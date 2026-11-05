# WAVE layout maps after Core unification

The unified compiler loses the specialized 8-, 16- and 32-bit WAVE map plans during constant folding. The checked loader recognizes all three in both compilers. On the post-unification graph, running `Optimizer.constants` alone turns the known-zero XOR and zero-distance shift into assignments. The map declaration survives, but the matcher no longer accepts the resulting instruction sequence. The final C output uses the ordinary byte loop. These cases extend [issue #87](https://github.com/vive-code-lang/vive/issues/87). The 24-bit map misses the specialization in both compilers and remains with [issue #108](https://github.com/vive-code-lang/vive/issues/108).

The original WAVE clock ran 1,024–1,039 samples per wide call, with the historical Clang C++ and Rust controls. The table shows median ns per call from seed 20261102. Each arrow compares `b5df8260c` with `c6014b6e7` on the same machine. Seed 7112026 repeated the direction of all four wide word regressions on each host. [Both seeded cohorts and checked IR trace](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/wave-layouts.json.gz)

| Host and width | Vive with Clang | Vive with GCC | Clang C++ | Rust |
| --- | ---: | ---: | ---: | ---: |
| Xeon, 16-bit | 31.1 → 308.5 | 31.6 → 149.0 | 31.2 | 34.8 |
| Xeon, 32-bit | 63.2 → 391.5 | 63.9 → 742.2 | 59.0 | 61.6 |
| M5 Max, 16-bit | 24.8 → 25.6 | 44.1 → 51.7 | 23.3 | 24.4 |
| M5 Max, 32-bit | 59.3 → 69.0 | 85.0 → 289.2 | 52.5 | 69.0 |

Short inputs contain 1–16 samples. On the M5, short 16-bit calls improved with both compilers. Short 32-bit calls held near 5 ns under Clang and rose from 4.5 to 6.4 ns under GCC. On the Xeon, Clang improved for both short widths and GCC regressed for both. Wide 24-bit calls kept roughly the same cost across unification. On the Xeon, Clang measured 611 → 593 ns against 77 ns in C++ and 95 ns in Rust. On the M5, Clang measured 370 → 371 ns against 394 ns in C++ and 43 ns in Rust. The records include every 8-bit, refused and mixed observation. [All ten selectable histories](../../../../studies/core/optimizer/README.md)

GCC 13 took 99.9 → 121.5 ms and 99.4 → 119.4 ms to compile the WAVE export in two opposite-order Xeon windows. Its object text grew from 3,898 to 6,347 bytes. GCC vectorized three loops before unification and four after it, with separate alias and tail paths. Disabling loop vectorization reversed both costs. The same source compiled in 54.0 → 44.8 ms and 52.2 → 43.5 ms, and text fell from 1,038 to 663 bytes. The scalar-loop control also lost throughput on several wide inputs. Clang 18’s ordinary compiler time fell from about 67 to 53 ms and its text fell from 1,521 to 875 bytes. [Fresh compiler clocks and vectorizer reports](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/compiler-observers.json.gz)

Each of four full runs covered all ten histories at all eight arm positions, for 640 observations per run and 8,192 calls per observation. Each public entry had address residue zero modulo 64 and all eight arms returned the same digest for each history. Xeon used logical CPU 12, Clang 18, GCC 13 and Rust 1.95 with x86-64-v3. The two M5 Max runs used Apple Clang 21, GCC 15 and Rust 1.96 during the reserved 10:27:50–10:27:59 UTC window. The 64-sample stock benchmark remains a separate 24-bit workload. [Run the wide cases](../../../../studies/core/optimizer/README.md)
