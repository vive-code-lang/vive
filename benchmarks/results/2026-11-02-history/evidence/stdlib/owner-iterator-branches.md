# Branches in resident owner iteration

On the Xeon 8573C, all 36 historical instruction counts and all 36 conditional branch counts reproduced exactly across both object link orders. The 24 original Vive/Rust profiles and 12 candidate Vive profiles each cover three real `state_query` calls. The full receiver also measured 36 corresponding Clang C++ and pre-/post-unification profiles. All 72 returned the expected digest. The six-provider default took 0.684 seconds with prepared actors. The complete measured run took 14.127 seconds with six jobs. [Individual observations and original values](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/owner-iterator-branches.json.gz)

| Provider | Instructions | Conditional branches | Simulated mispredictions | Simulated L1 data-read misses |
|---|---:|---:|---:|---:|
| Original Vive, 20254fbc7 | 6,684,909 | 1,179,678 | 26 | 147,461 |
| Candidate Vive, 5e458385 | 6,291,690 | 1,179,678 | 27 | 147,461 |
| Pre-unification Vive | 6,291,675 | 1,179,678 | 27 | 147,461 |
| Post-unification Vive | 6,291,675 | 1,179,678 | 27 | 147,461 |
| Rust 1.88 | 6,881,448 | 786,459 | 25 | 147,464 |
| Clang C++ 18 | 7,471,239 | 786,453 | 23 | 147,465 |

The table shows three forward scans over 65,536 individually allocated two-word owners with the driver linked first. Selecting less or greater after the first unequal word saves two instructions per element and retains six conditional branches. The word controls produced identical original and candidate linked images. Both unification issuers have the same instruction and branch counts on all twelve selected inputs. [Original profiles](../../../../../core/bench/slice-iter/traversal/owner-order/results/original-instructions.tsv) · [Candidate profiles](../../../../../core/bench/slice-iter/traversal/owner-order/results/candidate-instructions.tsv)

The emitted owner comparison tests the left and right bounds separately. A matched C treatment computes their common length before comparing each word. It passed all 6,400 pairs of lengths and data patterns and reduced the forward traversal to 983,067 conditional branches, while instructions rose to 6,881,496. This accounts for one of the two extra branches per owner against Rust and C++. The other branch and the elapsed effect of this treatment remain unresolved.

Simulated mispredictions matched 34 of the 36 original rows, with at most one event of difference. Simulated L1 data-read misses matched 19, with differences of up to 24 events. These observations exclude resident-state construction and destruction. [Commands and measurement boundary](../../../../studies/core/owner_iterator_branches/README.md)
