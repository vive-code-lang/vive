# Native word-narrowing pass

The dependency worklist reduced the 128-slot invalid-chain pass from 6.8 ms to 44.4 µs on the first Xeon seed. The same worklist cost more on the 16-instruction PNG CRC procedure, which has five locals. Its historical first and worklist solvers took 2.9 and 3.8 µs in this replay. The two unification issuers produced the original selected-slot, instruction and local counts on all eight inputs.

| Input | First solver, ns | Worklist, ns | Post-unification, ns | Paired post/pre, two seeds |
| --- | ---: | ---: | ---: | ---: |
| cold-128 | 281.7 | 270.5 | 268.6 | 0.996 / 0.998 |
| unrelated-128 | 111,754.2 | 64,656.4 | 65,017.4 | 1.001 / 1.002 |
| valid-128 | 116,048.1 | 80,483.2 | 80,564.6 | 0.993 / 0.996 |
| invalid-32 | 131,492.4 | 7,927.9 | 8,054.4 | 0.991 / 0.985 |
| invalid-64 | 917,998.5 | 17,830.2 | 18,043.2 | 0.999 / 0.992 |
| invalid-128 | 6,831,435.5 | 44,364.2 | 45,637.0 | 0.964 / 0.966 |
| png | 2,883.5 | 3,847.3 | 3,739.3 | 0.992 / 0.993 |
| unary | 11,002.5 | 7,506.1 | 7,435.4 | 0.996 / 0.992 |

Times are median nanoseconds per call on seed 20261027. The last column uses paired ratios on seeds 20261027 and 7112026. Each full seed exercised 544 warm-up and scored children, with zero busy-sibling retries. The first seed reproduced the case, actor, order and call count of every one of the 272 original children. The warm complete CLI took about nine seconds per seed on this Xeon.

The post-unification source control uses the proof-producing rescan on at most 16 instructions. On PNG, it took 2.2 µs versus 3.7 µs, with paired ratios 0.597 and 0.595. Its marked planner executed 31,488 versus 47,124 guest instructions. The other seven inputs followed the worklist and added exactly 50 guest instructions each. Their elapsed medians also rose across the two builds. The fixed instruction increment explains little of the change on the larger inputs, so the elapsed effect of code placement remains unresolved.

The counter observes the native planning function called by the scoring actor. The timer includes the scoring loop and the length of the selected list. Parsing and checking complete before both observations. The original first and worklist modules share the integer source base and entry-history theorem. The pre- and post-unification actors use their own checked procedures and native compiler modules.

[Runnable study](../../../../studies/core/word_narrow/README.md) · [Original pass table](../../../../../core/bench/optimizer/word-narrow/pass-cells.tsv) · [All original and fresh observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/optimizer/word-narrow-worklist.json.gz)
