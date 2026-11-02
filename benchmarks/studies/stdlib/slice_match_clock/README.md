# Shared-slice matching clocks

The complete call constructs both vectors, sums the haystack, runs the query and releases all owners. The prepared clock constructs its vectors once before timing and releases them after the last call. On the original 65,536-word matching prefix, the complete checked call took 0.398 times Rust in both link orders. The prepared checked query took 3.75 and 5.00 times Rust on the same input.

| Study | Original comparison | Cases | Admitted groups | Recorded children |
|---|---|---:|---:|---:|
| `stdlib-slice-match-lifecycle-clock` | Complete checked and Rust calls | 64 | 512 pairs | 1,548 |
| `stdlib-slice-match-prepared-clock` | Prepared checked and Rust queries | 64 | 512 pairs | 1,438 |
| `stdlib-slice-match-grouped-clock` | Prepared scalar, eight-element and Rust queries | 64 | 384 three-way groups | 2,007 |
| `stdlib-slice-match-edge-clock` | The same three roles on short and mismatched prefixes | 96 | 576 three-way groups | 2,634 |

Every original grid crosses 4,096 and 65,536 elements, plain words and independently allocated two-word owners, and two link orders. The ordinary modes cover the dispatch control, tail membership, matching prefix and suffix, final prefix mismatch, stripped prefix, sorted input and final inversion. The edge fixture adds lengths 0, 1, 7, 8, 9 and 32 and mismatches at positions 0, 7, 8 and halfway through a half-length pattern.

```sh
./benchmarks/bench study stdlib-slice-match-prepared-clock
./benchmarks/bench study stdlib-slice-match-edge-clock --events regrade
./benchmarks/bench study stdlib-slice-match-grouped-clock --original --cpu 4 --artifacts /tmp/vive-match-grouped
./benchmarks/bench study stdlib-slice-match-prepared-clock --frozen --kind word --size 65536 --mode 2
./benchmarks/bench study stdlib-slice-match-edge-clock --control --events instructions --kind word --size 4096 --mode 3 --mode 4
```

The normal entry uses two original geometries and the original balanced link-order process clock with a 20 ms target. `--original` restores the 175 ms target and every geometry. `--target-ms` changes the target while preserving the selected inputs and process admission. `--events regrade` independently checks every recorded result, executable and operand, group order, CPU and sibling eligibility, and displayed median and quartile. The saved records use executable basenames and retain the complete remaining argument vectors, process IDs, returned words and intervals. [Original observations](original-observations.json.gz)

The source builder restores Core at `75888df90`. The original whole-call comparison established byte equality between `fc6ddf700` and the public carrier `ab82a641c` for the checked products and for the Rust products after path remapping. The scalar prepared sources are `d5196080c` and `ddfb0e013`. The checked group and edge sources are restored from their retained Git changes. [Whole-call product comparison](source/carrier.json) · [Checked group](source/grouped.patch) · [Edge fixtures](source/edge-fixture.patch)

`--frozen` runs the same post-unification program through `b5df8260c` and `c6014b6e7`, with Clang++ and Rust controls over the same elements. The prepared C host calls the checked query specialization identified by the compiler's Lean resolver. `--control` uses the checked word equality primitive on the prefix or suffix view. Its other query modes retain the shipping implementation. The public C++ edge fixture preserves the original short patterns and both changed words in an owning mismatch. [Checked word control](source/word-prefix.patch)

Use Linux x86-64 with Clang 18, Rust 1.88 and Lean 4.19. The source and linked programs are cached. `--cache`, `--issuer`, `--before-core`, `--after-core`, `--lake`, `--cc`, `--cxx` and `--rustc` select existing installations. Use an available physical core with its SMT sibling idle for elapsed comparisons. [Measured results](../../../results/2026-11-02-history/slice-match-clocks.md)

The Xeon report compares both frozen compilers, Clang++ and Rust, including the checked word-slice control at full and short lengths. [Measured comparisons and issue routes](../../../results/2026-11-02-history/slice-match-clocks.md)
