# Splitting a prepared slice on a held key

The historical word traversal dropped from 1,114,193 guest instructions with the generic cursor to 327,742 with a borrowed-prefix scan on 65,536 words and one separator. Pre- and post-unification Core both produce the historical 193-byte word worker and 292-byte owning worker in every tested layout and density. No pre/post elapsed comparison passed the two-seed 5% screen. [Sources and commands](../../studies/stdlib/split_equality/README.md) · [Individual processes and counter comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/split-equality.json.gz)

| Source experiment | Original cells | Earlier child processes | Fresh child processes | Fresh admitted pairs |
| --- | ---: | ---: | ---: | ---: |
| Resident comparison and hoisting | 48 | 1,396 | 962 | 384 |
| Public equality operation | 32 | 830 | 640 | 256 |
| Held and probed keys | 48 | 1,254 | 960 | 384 |
| Direct operation versus Clang++ ranges | 8 | 236 | 160 | 64 |
| Prefix scan and separator density | 32 | 824 | 652 | 256 |
| **Total** | **168** | **4,540** | **3,374** | **1,344** |

Both sets admitted 1,344 pairs. The earlier run offered 1,934 groups and the fresh run offered 1,351. Each arm calibrates separately against the same target. The fresh Intel Xeon Platinum 8573C run used the original eight-pair protocol, 4,096/65,536 inputs, both link orders, Clang 18.1.3 and Rust 1.88.0. All 18 historical emitted C units, all 68 retained linked query bodies and 136 distinct original marked instruction counts matched. The six complete Callgrind cohorts contain 264 fresh observations including frozen issuer and control rows.

| Worker on 65,536 words | One separator | Separator every four words |
| --- | ---: | ---: |
| Original public direct equality | 524,346 | 786,474 |
| Bounded-index scan | 393,263 | 639,008 |
| Historical prefix scan, pre- and post-unification | 327,742 | 606,253 |
| Clang++ `std::views::split` | 327,749 | 589,877 |
| Rust slice split with a held key | 393,258 | 540,705 |

The frozen comparison used two independent eight-block seeds with a 35 ms target per arm. Six of the 48 case/baseline cells had a post/baseline median of at least 1.05 and a 95% lower bound above 1 in both seeds. All six were word inputs, and each appeared in one of the two stock link orders. [Xeon held-key split investigation](https://github.com/vive-code-lang/vive/issues/256)

| Stock comparison | 4,096 words, two seeds | 65,536 words, two seeds |
| --- | ---: | ---: |
| One separator, post/Clang++, kernel first | 1.764 / 1.703 | 1.236 / 1.211 |
| One separator, post/Rust, kernel first | 1.729 / 1.632 | 1.207 / 1.241 |
| Repeated separators, post/Rust, clock first | 1.325 / 1.326 | 1.259 / 1.300 |

The placement control linked the real post, Rust and Clang++ workers at start addresses congruent to 0, 16, 32 and 48 modulo 64. Every relink preserved the entire hot body. At matched residues the one-separator Rust comparison had no slower cell. The one-separator Clang++ comparison stayed within 1% of parity at 0, 16 and 32, but residue 48 reproduced the 4,096-word gap at 1.855 / 1.809 and the 65,536-word gap at 1.239 / 1.192. The dense Rust comparison ranged from 0.866 to 1.087 across matched placements. Only residue 16 exceeded 5% in both seeds. At 65,536 dense words Vive executed 65,548 more guest instructions than Rust, yet was faster at residue 48. The available observations establish a placement effect. Attributing it to a particular processor event requires hardware counters. [Related M5 placement study](https://github.com/vive-code-lang/vive/issues/148) · [Original four-placement self-comparison](../../studies/stdlib/slice_predicate/README.md)
