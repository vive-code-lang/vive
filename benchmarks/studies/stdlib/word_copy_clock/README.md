# Overlapping word-copy clocks

The two selectors time one move of 32,768 words within a freshly initialized
65,536-word vector. A right move copies words 0–32,767 to word 16,384. A left
move copies words 16,384–49,151 to word 0. The original C driver marks the
move with CLOCK_MONOTONIC_RAW. Each child folds the complete vector after
every move and checks the resulting value.

The word-only selector uses source 84aa06ddb and the a591dcb19 Core compiler.
Its scalar control uses source 753bc61a9 and compiler 943f4c94a. Clang++ runs
the original C++ implementation on the same input. Both link orders are
retained. The original selected, scalar and Clang++ functions occupied 87,
195 and 85 bytes. The general-scalar selector uses a separate source and
compiler, 6ef1dd68 and 72d9d919e, whose selected function occupied 78 bytes.

The normal entry builds the original compilers and six native programs once,
then takes two balanced pairs per direction, comparator and link order.
Each bounded child makes 32 complete copies. The full replay uses the original
per-cell call counts, sixteen 64-call pilots, eight balanced orders per cell,
a pinned Linux CPU, at least 0.98 child CPU/wall and an idle SMT sibling.
It retries full pairs that miss the historical admission rule. The recorded
counts came from a 175 ms whole-child calibration on the original host.

```sh
./benchmarks/bench study stdlib-overlapping-word-copy-clock
./benchmarks/bench study stdlib-overlapping-scalar-copy-clock
python3 benchmarks/studies/stdlib/word_copy_clock/run.py --cpu 68 --original-orders
python3 benchmarks/studies/stdlib/word_copy_clock/run.py --regrade
```

Source builds require Git, Lean 4.19, Clang 18, Clang++ 18 and Linux x86-64.
The cache defaults to the system temporary directory and can be set with
`--cache`. `--artifacts DIR` retains the fresh children and paired rows.
`--treatment general-scalar` selects the second source treatment for the
full replay or the archive regrade.

The word-only archive contains 162 children and 64 admitted pairs from 73
attempts. The general-scalar archive contains 180 children and 64 admitted
pairs from 82 attempts. `originals.json.gz` preserves the original operation
clocks, whole-child wall and CPU/wall, sibling ticks, complete-vector values,
group membership, and paired statistics. The regrade recomputes the original
admission, vector values, per-call medians and inclusive quartiles.

## Linux qualification

Each entry below is the median checked/comparator operation time. The two values in each cell use clock-first and kernel-first link order, respectively.

| Treatment | Right / scalar | Left / scalar | Right / Clang++ | Left / Clang++ |
| --- | --- | --- | --- | --- |
| word-only | 0.209 / 0.211 | 0.201 / 0.202 | 0.995 / 0.998 | 0.997 / 1.003 |
| general-scalar | 0.210 / 0.209 | 0.201 / 0.201 | 1.001 / 0.997 | 0.998 / 1.001 |

On the Intel Xeon Platinum 8573C, the two full cohorts admitted 64 of 67 and 64 of 64 pairs. The two normal commands completed in 0.19 and 0.18 seconds with built programs. All 12 linked addresses and extents reproduced. The fresh profiles and the independently rebuilt normal cache produced byte-identical complete programs for all 12 roles and placements.

The source comparisons reproduced six pristine/outlined C files, four complete Clang objects, six marked function bodies and three original instrumented translation units. The complete comparisons, sample counts and operation medians are in `qualification.json`.
