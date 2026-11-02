# Mutable slice traversal instruction studies

Three Linux x86-64 studies rebuild the original checked visitors and Rust 1.88 callers. Each counts instructions between the original Callgrind markers. The interval includes acquiring the cursor or child, finding the next range, visiting it and finishing the traversal. Input construction and the final digest of the complete parent buffer run outside the interval.

| Study | Original marked observations | Complete word and owner histories |
| --- | ---: | ---: |
| `stdlib-mutable-adjacent-groups` | 448 | 1,564 and 390 |
| `stdlib-mutable-predicate-splits` | 216 predicate and 28 fixed-width controls | 3,754 and 866 |
| `stdlib-mutable-one-sided-takes` | 80 | 2,404 and 710 |

Each default command runs a short selection of real marked cells and compares every original functional trace against both checked and Rust output. Use `--full` for every measured size and source alternative. Cold preparation uses Git, Lean 4.19, Clang, Rust and Valgrind. The original Clang 18.1.3 and Rust 1.88 profiles use the x86-64-v3 instruction set.

```sh
./benchmarks/bench study stdlib-mutable-adjacent-groups
./benchmarks/bench study stdlib-mutable-predicate-splits
./benchmarks/bench study stdlib-mutable-one-sided-takes
./benchmarks/bench study stdlib-mutable-adjacent-groups -- --full --jobs 4 --output /tmp/groups.json
```

## Adjacent groups

The 65,536-singleton forward case borrows the entire allocation. The earlier reader opened a view of the remaining interval for every group. Scanning with absolute endpoints in the existing child reduced the count from 4,390,964 to 2,490,393. The final shared caller recorded 2,490,391. Rust used 1,638,418. Cropping the same allocation by one quarter at each end visits 32,768 singleton groups and reduced the count from 2,195,508 to 1,245,207, with 819,218 in Rust. The other cells exercise owning cursors, both traversal directions and real group reversals. [Original library](https://github.com/vive-code-lang/vive/blob/90e6dc09a/core/std/slice_chunk_by_mut.vive) · [Original measured caller](https://github.com/vive-code-lang/vive/blob/90e6dc09a/core/bench/slice-split/mutable/measure.vive) · [All eight instruction tapes](original.tsv)

Six supplementary native cases time the same source region in the pre- and post-unification compilers and independent Clang++ and Rust controls. Both M5 and Xeon ran two paired seeds. [Native inputs and complete-parent oracles](../../../cases/stdlib/slices/std_slice_mutable_split/workload.cpp) · [Paired native evidence](../../../results/2026-11-02-history/evidence/stdlib/mutable-adjacent-native.json.gz)

A checked word specialization reused the validated child geometry for each mutable group, saving 524,286 instructions in the 65,536-singleton case. A combined adjacent bounds check saved another 65,535. Hoisting the invariant view alone changed zero. All four diagnostic products preserved all 40 measured outputs. Run `python3 benchmarks/studies/stdlib/mutable_groups/diagnose.py` to repeat the marked controls. [Source changes and instruction counts](diagnostics/)

## Predicate splits and endpoint takes

Six predicate implementations each run 18 original cells. At 65,536 words, the selected shared scan used 1,597,587 instructions when every eighth word separated pieces, 385,195 with no separator and 6,488,211 with dense separators. The corresponding Rust counts were 1,105,970, 639,047 and 2,293,810. A separate four-argument fixed-width chunk client checks the shared range visitor on seven shapes at two sizes. [Published predicate comparison](https://github.com/vive-code-lang/vive/blob/076b6925f/core/bench/slice-split/mutable/README.md) · [Predicate tapes](original-splits.tsv) · [Fixed-width control](original-fixed.tsv)

The endpoint study takes prefixes, inclusive prefixes and suffixes and edits the first or last resident. It includes an alternating endpoint caller, single eight-word takes and traversal to exhaustion. The selected split-tail implementation and the whole-buffer indexed trial used the same instruction count in all 20 paired cells. [Original caller](https://github.com/vive-code-lang/vive/blob/1611b5c81/core/bench/slice-split/mutable/measure.vive) · [Endpoint tapes](original-takes.tsv)

The public `8cb65a78` issuer regenerated all 17 historical timed C units byte for byte. The source list names each original Git revision and any public donor and retained delta needed to rebuild it. The compressed fixtures contain the original numerical inputs and complete expected word, predicate, visitor and owner-release outputs. Vive source and the retained deltas use Apache-2.0 WITH LLVM-exception. [Source revisions](sources.json) · [Linux qualification](qualification-linux.json) · [Project license](../../../../LICENSE)
