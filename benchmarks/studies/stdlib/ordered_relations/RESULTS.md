# BTreeSet relation results

Both frozen Core issuers produced byte-identical active executables for all three held relation treatments and the shipping library. The historical choice of where to perform endpoint checks mattered under GCC 13. With the shipping library and Clang 18, the largest repeated gap against Rust was the borrowed merge over two populated trees. [Raw observations and paired intervals](qualification.json.gz) · [Existing ordered-set investigation](https://github.com/vive-code-lang/vive/issues/150)

## Historical program selection

Public-source reconstruction reproduced all three original Vive C exports, GCC kernel objects, C clock objects and complete ELF images byte for byte. The prior, combined and selected exports measured 53,249, 55,353 and 55,899 bytes. Their linked programs measured 37,328, 37,360 and 37,328 bytes. The GNU C++ control also reproduced its original ELF. The reissued Rust 1.88 control passed all 24 digests and its text section had the original 666,422-byte extent, though the section contents differed. The original confirmation used the recovered Rust executable. A separate normal-launcher confirmation also graded 108 children with the reissued source programs.

The 24 original treatment cells ran again in their recorded order with their original repetition counts. All 144 pilots and 864 timed children passed on Xeon Platinum 8573C CPU 68 with zero busy ticks on sibling 69. The table compares the selected split endpoint check to the prior scan. A ratio below one means the selected program finished the complete lifecycle sooner. Even setup-only cells and paired intervals are in the numerical report.

| Active query | Original 4,096 | Fresh 4,096 | Original 65,536 | Fresh 65,536 |
| --- | ---: | ---: | ---: | ---: |
| Equal subset | 0.985 | 0.985 | 0.988 | 0.985 |
| Interleaved disjoint | 0.986 | 0.987 | 0.987 | 0.989 |
| Separated disjoint | 0.744 | 0.739 | 0.732 | 0.721 |
| Contained skew subset | 0.986 | 0.997 | 1.043 | 1.053 |
| Separated skew disjoint | 0.895 | 0.899 | 0.841 | 0.847 |
| Repeated extrema | 0.991 | 0.998 | 1.001 | 1.001 |

Separating endpoint checks from the scan saved work on interleaved keys. At 4,096 entries the original combined version executed 13,133,464 guest instructions, versus 10,233,780 for the selected version. For separated sets the selected version avoids opening the two scan cursors and executed 4,670,726 instructions, versus 7,340,651 for the prior scan. All 18 historical instruction, conditional-branch, indirect-branch and indirect-miss counts reproduced exactly. Simulated conditional misses were four to seven lower in the new profiles.

The separate 65,536-key confirmation repeated all 108 admitted children from the original 36 three-way permutations. Their minimum CPU/wall fraction was 0.99842. The 2,496-child initial four-way tape and the 1,008-child selected three-language tape are also retained and executable. Their fresh checks used the bounded selections. The earlier interrupted 529-child run is recorded separately and contributes no comparison.

## Frozen compilers and shipping library

Two seeds each ran all 24 shapes with eight programs and 16 balanced blocks on the held library, then seven programs and 14 balanced blocks on the shipping controls. All 10,848 timed children passed on the first admission. Linking just the active kernel and clock objects produced identical before/after ELF images of 24,976 bytes for the prior scan, 25,040 for the combined endpoints, and 25,008 for the split endpoints and shipping library. The ordinary linked programs also contain a separate runtime object whose contents changed across the compiler revisions.

The original large contained subset took 1.053× the prior scan in the full repeat, with a paired median interval of 1.051–1.057. Skipping the endpoint checks only for a small subset changed the whole-program median to 1.000–1.001× the original selected program and 0.996–1.000× the shipping selection. The control removed 3,260 marked instructions from the shipping 40,045,194-instruction complete history. This intervention did not reproduce a material shipping wall-time gain.

## Resident query loop

The following intervals start after both sets are built and stop before either is destroyed. Two seeds ran 12 balanced four-arm blocks at each size and mode. All 2,304 timed children passed. The figures below use 65,536 keys. Each timer contains eight original relation queries or 128 repeated extrema rounds, including the digest fold. The shipping Vive empty interval for the equal-set control was 99–109 ns. Each full resident comparison and its even-mode control also passed a separate marked instruction run.

| Query | Whole Vive / Rust | Resident Vive / Rust | Resident Vive / Clang C++ | Resident Vive Ir | Resident Rust Ir |
| --- | ---: | ---: | ---: | ---: | ---: |
| Equal subset | 1.861–1.866 | 3.812–3.841 | 1.102–1.106 | 105,915,974 | 24,317,735 |
| Interleaved disjoint | 1.735–1.744 | 2.668–2.676 | 1.116–1.119 | 111,158,857 | 38,823,439 |
| Separated disjoint | 1.284–1.289 | 1.863–1.911 | 2.752–2.779 | 2,170 | 1,751 |
| Contained skew subset | 1.096–1.097 | 1.824–1.832 | 2.716–2.749 | 10,125,274 | 4,771,537 |
| Separated skew disjoint | 0.961–0.963 | 2.564–2.571 | 2.845–2.846 | 3,586 | 1,559 |
| Repeated extrema | 1.283–1.284 | 1.787–1.811 | 3.924–3.999 | 52,134 | 23,198 |

The comparable-size cases run the two-cursor merge in `core/std/btree_set.vive`. The original allocation audit shows 16 additional cursor allocations for eight equal-subset queries, while Rust and C++ allocate none in that phase. The marked instruction totals also include key comparison, advance and disposal. Separating cursor allocation from comparison and traversal requires a control for each operation. The 32:1 contained case uses per-key lookup in the larger tree. Both routes are in the existing ordered-set work item. [Library implementation](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/std/btree_set.vive) · [Original allocation counts](https://github.com/vive-code-lang/vive/blob/2b88ac181fe94e8aa5c57c982d75a99115137b30/core/bench/btree-relations/results/allocations.tsv) · [Issue #150](https://github.com/vive-code-lang/vive/issues/150)
