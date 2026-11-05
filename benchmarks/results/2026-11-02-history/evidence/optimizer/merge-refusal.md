# Internal stable merge and partial refusal

The original four-role replay reproduced all 960 child selections and call counts in the published order. On the first seed, outlining reduced a valid 4,096-record merge from 4.1 to 3.3 µs. A source one word too short reversed the result, taking 4.9 versus 4.2 µs. Forcing the checked helper inline took 4.0 µs and snapshotting both owner pointer/length pairs took 4.6 µs.

| Case | Pre-range, ns | Outlined, ns | Post-unification, ns | Clang++, ns | Rust, ns | Paired post/pre, two seeds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 32:valid | 35.9 | 28.2 | 29.8 | 41.7 | 43.6 | 1.000 / 1.006 |
| 32:short-source | 35.8 | 44.6 | 33.5 | 39.2 | 38.4 | 1.001 / 1.005 |
| 32:early-refusal | 2.4 | 4.5 | 4.2 | 2.9 | 3.0 | 1.004 / 1.001 |
| 32:short-destination | 20.4 | 16.3 | 16.6 | 22.5 | 22.5 | 1.002 / 1.001 |
| 32:short-records | 33.9 | 26.0 | 28.0 | 38.9 | 38.0 | 0.998 / 1.000 |
| 4096:valid | 4,149.7 | 3,310.9 | 3,454.3 | 4,875.0 | 4,724.9 | 1.000 / 0.982 |
| 4096:short-source | 4,160.1 | 4,894.3 | 4,309.0 | 4,870.6 | 4,701.1 | 1.001 / 0.996 |
| 4096:early-refusal | 8.6 | 13.3 | 11.7 | 7.5 | 7.7 | 1.011 / 1.012 |
| 4096:short-destination | 2,058.8 | 1,657.7 | 1,741.0 | 2,448.0 | 2,366.8 | 1.000 / 1.002 |
| 4096:short-records | 4,117.7 | 3,285.4 | 3,449.7 | 4,870.9 | 4,706.1 | 0.999 / 1.000 |

Each seed scored 1,920 children across the historical and current four-role groups. Both seeds had zero busy-sibling retries. Each provider also passed all ten status and destination checks. The two outlined issuers emitted byte-identical C. The current pre- and post-unification workers had identical marked instruction counts on all ten inputs.

The current C++ and Rust controls cache the head index and key of each sorted run. On the valid 4,096-record merge, the post-unification worker executed 77,873 instructions, Clang++ 116,800, and Rust 122,967. The immediate refusal exposed a different cost. Both Vive issuers executed 64 instructions, compared with 41 for Clang++ and 44 for Rust.

After the range fast paths fail, the checked body tests the first source access again. The control returns at that boundary when both ranges need a comparison and the right cursor is already out of bounds. It preserves all ten outcomes and complete destinations. It reduced both immediate refusals from 64 to 37 instructions. The 32-record cell fell from 4.2 to 2.9 ns per call, with paired ratios 0.686 and 0.657. The two late short-source cells added two instructions per call and the other six cells had identical counts. The 4,096-record history batches 32 calls, while the 32-record history batches 1,024.

[Runnable study](../../../../studies/core/merge_refusal/README.md) · [Original 960 rows](../../../../../core/bench/optimizer/value-ranges/results/merge-refusal.tsv) · [All original and fresh observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/merge-refusal.json.gz)
