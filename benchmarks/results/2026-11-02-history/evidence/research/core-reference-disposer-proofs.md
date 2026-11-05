# Reference disposer proofs

The membership-proof disposer executes more guest instructions than its partial parent on all five retained inputs. The direct proof restores the parent’s release function instruction-for-instruction. It also restores every observed function count on the four smaller inputs. The 4,096-word buffer adds 194 allocator instructions across two releases.

| Original state | Elements × scored releases | Historical first / direct / direct replay | Fresh first / parent, two seeds | Fresh direct / parent, two seeds | Guest instructions, parent / first / direct |
|---|---:|---:|---:|---:|---:|
| record | 8 × 8,192 | 1.059 / 1.085 / 1.060 | 1.007 / 1.008 | 0.989 / 0.996 | 16,180 / 16,450 / 16,180 |
| buffer | 256 × 256 | 1.084 / 1.057 / 1.074 | 1.027 / 1.020 | 1.027 / 1.015 | 417,365 / 425,045 / 417,365 |
| compact | 256 × 256 | 1.061 / 1.062 / 1.075 | 1.028 / 1.035 | 1.008 / 0.995 | 533,457 / 541,175 / 533,457 |
| indexed | 256 × 256 | 1.055 / 1.092 / 1.087 | 1.029 / 1.035 | 1.019 / 1.015 | 430,197 / 437,877 / 430,197 |
| buffer | 4,096 × 24 | 1.094 / 1.057 / 1.068 | 1.029 / 1.023 | 1.043 / 1.023 | 6,774,671 / 6,897,745 / 6,774,865 |

Each elapsed observation covers the original compiled Lean release loop. Each fresh seed accepted 24 balanced pairs per implementation and input on Xeon CPU 72. Sibling 73 recorded zero busy ticks throughout both windows. The instruction column covers the warm and scored invocation of the original private `runOne` under Callgrind. Each invocation checks the complete released-memory digest.

The parent and direct release bodies each contain 5,603 unlinked code bytes and 120 matching relocation offsets and targets. The first proof uses 5,780 bytes and 125 relocations. Its 256-word buffer adds 7,680 guest instructions, all inside the membership-based release helper. On the largest buffer, the direct proof’s 194-instruction difference consists of 100 additional instructions in `_mi_malloc_generic`, 96 in `mi_find_page` and two fewer in `mi_malloc`. The original elapsed slowdown was larger than either fresh seed. Its size remains unexplained by the fresh instruction counts.

Fresh whole-compiler text grew by 17,088 bytes with the first proof and 13,824 bytes with the direct proof. The original increases were 17,504 and 14,208 bytes. An independent parent build with an empty Lake object cache reproduced the fresh parent’s 28,589,396-byte text section. The reason its absolute extent differs from the older 28,606,304-byte image remains unresolved. All three freshly built compilers emitted identical C for the ordinary fault-stack and file/heap unwind entries, 1,836 and 7,163 bytes respectively.

Run `./benchmarks/bench study core-reference-disposer-proofs` for the bounded clock, or add `-- --full --cpu CPU --sibling SIBLING` for both full 24-pair panels. Add `--instructions` to count the same release entry under Valgrind. The pre-/post-unification reference study is available separately as `core-reference-disposer`. [Original experiment](https://github.com/vive-code-lang/vive/tree/419af4f96da48be3b3199787093df02e57f634c7/core/bench/resource/fault-stack/timing) · [Raw pairs, controls and profiles](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-reference-disposer-proofs.json.gz)
