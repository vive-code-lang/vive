# Original Rust and C++ unread-vector clocks

The first public vector cursor comparison ran Vive against Rust on 56 inputs. The next used the same inputs and added Clang++. Both timed complete lifecycles, from vector construction through disposal. Their inputs include 20 of length 4,096 that the later five-arm experiment left out. These cover build/pop, alternating iteration, middle-half drain, early prefix-drain close, and empty middle drain for both element types and link orders. [Study commands](../../../../studies/core/cursor_views/README.md#earlier-rust-and-c-comparisons)

| Recorded comparison | Source | Pilot and measured children | Admitted groups / attempts | Reproduced table rows |
| --- | --- | ---: | ---: | ---: |
| Vive and Rust 1.88 | `e71f3165` | 1,268 | 448 / 522 | 56 |
| Vive, Rust 1.88 and Clang++ 18 | `fd05c728` | 1,506 | 336 / 390 | 112 |

Regrading all 2,774 original children reproduced the complete published tables, including median time per call and paired quartiles. The first protocol admitted eight pairs per input. The second admitted each of the six three-arm orders. Both targeted 175 ms per child. The portable receipt retains each returned digest, repeat count, measured interval, CPU utilization, sibling ticks and group order. [Portable child tapes and fresh results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-unread-cursor-original-profiles.json.gz)

The fresh Linux qualification used a Xeon Platinum 8573C, Clang 18.1.3 and Rust 1.88. The first issuer was built from `a3f54bf4`, whose compiler and runtime sources match the recorded `e71f3165` revision. The second was built from `fd05c728`. Both emitted identical C and relocatable objects for the two exports, and identical executables in both link orders. The independently built Rust and Clang++ executables also matched those used for the five-arm study when built from the same control source paths.

| Fresh comparison | Normal input and prepared wall time | Digest checks across 56 inputs | All 56 inputs at the quick budget |
| --- | --- | ---: | --- |
| Vive and Rust | 4,096-word partial prefix drain, 0.306 s | 112 | 112 quiet pairs, 7.715 s |
| Vive, Rust and Clang++ | 4,096-owner alternating iterator, 0.355 s | 168 | 112 quiet triples, 12.830 s |

The short fresh clock used two opposite orders per input and a 30 ms target. The 4,096-word partial prefix drain took 1.453× Rust, versus 1.466× in the original two-arm schedule. The 4,096-owner alternating iterator took 1.000× Rust and 0.948× Clang++ in the fresh triple, versus 1.022× and 0.971× originally. The separate unification comparison and text-placement experiment measure the later compact-cursor source. [Pre/post and placement measurements](core-unread-cursor-clocks.md)
