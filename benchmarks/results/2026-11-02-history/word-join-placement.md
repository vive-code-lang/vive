# Allocating word joins

The pre- and post-unification compilers produced byte-identical whole executables for the selected word library in both link layouts. Across seven original inputs, no post/pre or post/Clang++ comparison cleared the two-seed 5% slowdown screen. The 4,096 short rows with a one-word separator were slower than Rust in both layouts. [Raw pairs, instructions and object comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/word-join-placement.json.gz)

The checked worker joins borrowed rows into one newly allocated word buffer. The C++ control reserves a vector and inserts each row and separator. The Rust control calls `rows.join(sep)`. All three clocks include planning, allocation and copying. They build the inputs before the clock and read every returned word before disposing of the output. The second layout inserts 193 bytes of padding between the clock and worker objects. [Original clock builder](https://github.com/vive-code-lang/vive/blob/290f9dade0b851b9747bf5333d5a03e33c66dae5/core/bench/slice-join/clock_products.py)

## Original shapes

Each cell gives the selected word worker’s paired time divided by the baseline time, first in the clock-first layout and then in the padded layout. The fresh Xeon run used the original seven inputs, 30 ms pilot floor, 175 ms child CPU target and eight admitted pairs per comparison.

| Input | Rows × words per row | Separator words | Selected / prior Vive | Selected / Clang++ | Selected / Rust |
|---|---:|---:|---:|---:|---:|
| no-rows | 0 × 0 | 1 | 0.999 / 1.002 | 0.988 / 0.987 | 0.994 / 0.997 |
| empty-rows | 4,096 × 0 | 1 | 0.232 / 0.308 | 0.067 / 0.086 | 0.080 / 0.079 |
| one-row | 1 × 65,536 | 4 | 0.958 / 0.960 | 0.996 / 0.999 | 1.001 / 1.001 |
| large-rows | 16 × 4,096 | 1 | 0.216 / 0.216 | 0.998 / 0.991 | 0.998 / 0.996 |
| medium-rows | 256 × 256 | 4 | 0.246 / 0.247 | 0.963 / 0.962 | 1.022 / 1.018 |
| short-rows | 4,096 × 16 | 1 | 0.521 / 0.517 | 0.650 / 0.797 | 1.115 / 1.147 |
| no-separator | 256 × 256 | 0 | 0.744 / 0.744 | 0.989 / 0.985 | 0.994 / 0.994 |

The two original selected releases, `64e489ec` with `6ad9f112` and `290f9dad` with `ef33255f`, reissued the same 5,937-byte checked C unit, 6,206-byte marked C unit and 4,952-byte word object. The prior word library was `590a8fd1`. The controls used Clang 18.1.3, C++17 and Rust 1.88.0 with x86-64-v3. Matching the clock’s C assertion filename reproduced all eight retained dedicated executables byte-for-byte. The two retained initial predecessor programs and six relinks of retained initial objects also matched. The default source paths changed the recorded assertion string in the clock object. [Source qualification and paired observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/word-join-placement.json.gz)

The unadjusted historical clock recorded 6,536 children and admitted 288 pairs. All six no-row comparisons remained unfilled. The corrected initial clock recorded 1,204 children and admitted 336 pairs. The dedicated clock recorded 936 children and admitted 336 pairs. The replay verifies the child outputs, per-child call counts, admission decisions, all three reported quartiles and both rounded arm medians. [Original child records](../../studies/stdlib/word_join_placement/original-observations.json.gz)

## Short-row cost

The frozen post/Rust medians were 1.133× and 1.214× in clock-first, and 1.192× and 1.177× in clock-padded. Each seed used 336 admitted pairs over all cases and baselines, a 35 ms child CPU target and a 10 ms quiet-sibling interval. The full original replay uses a 75 ms quiet-sibling interval. A separate 48-pair short-row replay used the byte-identical dedicated products, the original 175 ms target and process nice value 19. [Paired cohorts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/word-join-placement.json.gz) · [Issue #235](https://github.com/vive-code-lang/vive/issues/235)

With eager symbol binding and the original `join_work` marker, Vive ran 356,721 guest instructions and Rust ran 283,812. Both made 8,191 libc copies costing 143,347 instructions. The worker itself accounted for 213,026 Vive instructions and 140,107 Rust instructions. The C++ vector insert control used 655,808 instructions. [Marked profiles](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/word-join-placement.json.gz)

One checked intervention writes a one-word separator directly on the nonempty-row path. It reduced the copy count to 4,096 and the complete join to 270,728 instructions, with the same digest on every bounded and original input. It took 0.926× and 0.932× stock in clock-first and 0.947× and 0.943× in clock-padded. All four paired 95% upper bounds were below 0.971. The 16 wide rows and four-word-separator controls stayed within 2% of stock in each seed and layout. [Checked intervention](../../studies/stdlib/word_join_placement/single-word.patch)

Generic word-clone joins have a separate optimization that delegates to this bulk worker. [Issue #141](https://github.com/vive-code-lang/vive/issues/141)

## Replay

```sh
./benchmarks/bench study stdlib-word-join-placement --events regrade
./benchmarks/bench study stdlib-word-join-placement --case short-rows --out /tmp/word-join-quick
./benchmarks/bench study stdlib-word-join-placement --edition single-word-separator \
  --after-core /path/to/post/core --events instructions --original --case short-rows \
  --out /tmp/word-join-ir
```

The bounded cases use the same checked workers and digest, with smaller row sets and a 15 ms child CPU target. For a fresh complete schedule use `--original` on an available physical CPU with a parked SMT sibling. The study retains each child, pair, checked unit, object and linked product for diagnosis. [Study usage](../../studies/stdlib/word_join_placement/README.md)
