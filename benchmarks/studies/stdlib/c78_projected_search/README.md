# Projected binary search on prepared owners

Run `./benchmarks/bench study stdlib-c78-projected-owner-search` on Linux. The bounded command measures 1,024 mixed searches among 257 sorted owners with the C78 issuer, both shipping issuers, Rust 1.88 and Clang++ 18. Add `-- --profile original` for the four original checked roles, both shipping compilers and both controls at 0, 17, 257 and 4,096 residents. Use `-- --roles after --size 17 --shape repeated-hit` for a single real marked arm. `--capture-dir` retains each complete output, stderr and Callgrind profile.

Each resident owns a two-word payload. The first word is four times its group index, so four adjacent residents compare equal. Each search projects that word by shifting it right by one. The shared C driver prepares all owners and needles, starts Callgrind, invokes the selected query 1,024 times and stores each packed index and hit bit. It stops the counter before releasing residents or printing answers. Rust uses `binary_search_by_key` on boxed slices. Clang++ uses `upper_bound` on 16-byte owning descriptors and selects the last matching index. The receiver checks the complete output against independent bisection before and during profiling. Each checked program also refuses an owner with no first word and then searches the replacement owner while preserving both payload words. [Common driver](source/key-prebuilt-driver.c) · [Original Rust control](source/key-prebuilt-stock.rs) · [Clang++ control](source/stock.cpp)

The original producer used source `5dabb7ed` and issuer `e8f38979`. The validated source `c2f90315` used the same issuer. C78 used source and issuer `7c01d65a`, whose complete compiler and runtime trees match public `5616ea4`. The canonical source and issuer at `940960139` use the same nativeC implementation, target and runtime as public `e8f38979`. Its separate declaration-tool build target differs. The producer, canonical checkpoint and C78 emitted the same 6,276-byte C unit. The validated source emitted 6,248 bytes and took a different path through the probe and answer procedures. All four historical cohorts have 24 marked Vive/Rust counts and complete 1,024-answer frames. The two shipping issuers compile the authenticated C78 query and its stdlib body. [Original measurements and emitted units](original.json.gz) · [Checked query](source/projected-query.vive) · [C78 search procedures](source/slice-search-by.vive) · [Validated search procedures](source/validated-slice-search-by.vive)

## Xeon qualification

All 96 retained marks were regraded against their complete output and Callgrind totals. The four historical roles reproduced their original C and all marked instructions. The full eight-arm, 96-process replay took 9.67 seconds on two available CPUs. A warm bounded run took 0.59 seconds for five arms, and the single-arm 17-resident command took 0.19 seconds. The archived producer and canonical tapes appeared in another source packet. All 72 producer observation files and all 75 canonical files in that transfer matched the first copies byte for byte. [Qualified counts and source roles](results/xeon-8573c.json)

The producer, canonical checkpoint, C78 and both shipping issuers produce the same complete 16,536-byte executable. For the mixed 1,024-query stream the matched instruction counts are:

| Residents | Checked | Rust | Clang++ | Checked without zero branch | Rust gap closed |
|---:|---:|---:|---:|---:|---:|
| 0 | 14,350 | 15,374 | 19,470 | 14,350 | — |
| 17 | 126,990 | 120,164 | 106,847 | 121,870 | 75.0% |
| 257 | 200,718 | 189,796 | 177,021 | 191,502 | 84.4% |
| 4,096 | 256,014 | 242,020 | 249,545 | 243,726 | 87.8% |

Clang's 143-byte checked callback contains a zero branch immediately after subtracting `floor(n/2)` from `n > 1`. The earlier singleton exit and the positive remainder make this branch unreachable. Deleting just that two-byte conditional jump preserves the full output, wrong-parent refusal, linked missing-payload refusal and retry. A per-instruction profile counted 12,288 executions at `run_query+0x42` for the 4,096-resident mixed stream. An independent C-level positive-remainder assumption left all 12 original counts unchanged. These are marked guest instruction measurements. [Raw profiles and disassembly](results/marked-profiles.json.gz)

Clang++ checks the payload length before loading its first word. On mixed input, Clang++ reads 5,120 and 9,216 projected payloads at 17 and 257 residents. Vive and Rust read 6,144 and 10,240. All three read 13,312 at 4,096 residents. The complete record includes a separate 48-process shipping confirmation, 24 intervention marks, three address profiles and 36 per-address payload-read profiles. [Results by needle stream](results/xeon-8573c.json) · [Public API carry](https://github.com/vive-code-lang/vive/issues/34)

Run `./benchmarks/bench study stdlib-c78-projected-owner-search -- --profile original --roles after after-positive-remainder after-no-empty-branch rust cpp` to compare the unchanged Clang 18 output with both controlled treatments.

The marked cost of the redundant zero exit is tracked in [issue #252](https://github.com/vive-code-lang/vive/issues/252).
