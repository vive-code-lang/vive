# Word maps and checked loop optimization

Vive finished the ten full-size [Benchmarks Game programs](../../../examples/benchmarks-game/README.md) in **6.2% less time on M5 Max** and **9.1% less time on Xeon**, using the sum of the ten medians. The algorithms and the C++ and Rust controls are unchanged. Word-key counting and the five-body simulation account for most of the time saved.

## Full-size native runtime

Seconds per single-threaded process, median of four rounds. Lower is faster. Each round rotated the starting language. Builds, input generation for the three consumers and output comparisons are outside the clock. Startup, the peak-memory measurement launcher and file I/O are inside.

| Program | M5 prior → Vive | M5 Clang C++ | M5 Rust | Xeon prior → Vive | Xeon Clang C++ | Xeon Rust |
|---|---:|---:|---:|---:|---:|---:|
| binary-trees | 9.802 → 9.794 | 10.081 | 9.341 | 13.837 → 14.384 | 13.695 | 12.079 |
| fannkuch-redux | 23.072 → 23.179 | 21.952 | 21.384 | 37.377 → 37.104 | 38.993 | 41.917 |
| fasta | 1.931 → 1.972 | 1.999 | 2.004 | 4.112 → 4.124 | 4.082 | 3.918 |
| k-nucleotide | 7.619 → 5.287 | 4.247 | 6.873 | 19.887 → 11.500 | 7.319 | 15.368 |
| mandelbrot | 7.661 → 7.867 | 7.701 | 7.704 | 18.439 → 18.477 | 18.214 | 18.477 |
| n-body | 3.005 → 1.587 | 1.641 | 2.950 | 4.055 → 2.851 | 2.624 | 3.578 |
| pidigits | 0.358 → 0.317 | 0.255 | 0.265 | 0.860 → 0.655 | 0.538 | 0.517 |
| regex-redux | 1.104 → 1.108 | 1.219 | 1.144 | 2.192 → 2.186 | 2.113 | 1.959 |
| reverse-complement | 0.326 → 0.335 | 0.295 | 0.303 | 0.974 → 0.988 | 1.070 | 0.832 |
| spectral-norm | 0.782 → 0.782 | 0.762 | 0.777 | 2.317 → 2.307 | 1.673 | 1.640 |
| Sum | 55.660 → 52.229 | 50.152 | 52.745 | 104.050 → 94.577 | 90.322 | 100.284 |

The sum weights long programs more heavily. Vive took 4.1% more time than C++ and 1.0% less time than Rust on M5, 4.7% more time than C++ and 5.7% less time than Rust on Xeon. The controls use the same algorithms and their languages’ standard collections. These results apply to this set of programs. The [Game’s entries](https://benchmarksgame-team.pages.debian.net/benchmarksgame/) also include different algorithms and parallel implementations.

Weighting each program equally gives a different comparison. The geometric mean of the ten Vive/C++ runtime ratios was 1.051 on M5 and 1.109 on Xeon. The Vive/Rust ratios were 0.952 and 1.046. Below one favors Vive.

The prior and final builds produced identical machine code for binary-trees, fasta, mandelbrot, regex-redux, reverse-complement and spectral-norm on both machines. Fannkuch was also byte-identical on M5. Small changes on these rows give an idea of timing noise. Vive’s four observations spanned 13.99–16.73 s for Xeon trees and 7.61–7.96 s for M5 mandelbrot. Compare against the prior binaries in this run. Conditions differed in the [earlier storage and inlining study](../2026-11-21-benchmarks-game/README.md).

### Peak resident memory

Median peak RSS in MiB, rounded to whole units. Other programs used less than 5 MiB at the median. Each host has its own allocator and operating system.

| Program | M5 Vive / C++ / Rust | Xeon Vive / C++ / Rust |
|---|---:|---:|
| binary-trees | 130 / 130 / 130 | 257 / 259 / 257 |
| k-nucleotide | 376 / 506 / 372 | 375 / 370 / 371 |
| regex-redux | 195 / 305 / 195 | 149 / 195 / 149 |
| reverse-complement | 246 / 500 / 246 | 243 / 259 / 244 |

## Three changes

1. **Word keys in the owned hash map.** The table multiplies the key by an odd Fibonacci multiplier and takes the high bits of the result for placement. Insert, lookup, growth and deletion agree on the same home bucket. Full equality still decides a match. Other key types, custom policy maps and public structural hashes keep their behavior. Iteration order can change. Rebuild modules that exchange a live word map together. Deliberately colliding keys can still give linear probe chains. [Map implementation](../../../core/std/owned_hash_map.vive)
2. **Checked word arithmetic.** Core bounds a loop-carried value by a recurrence of the form `x′ ≤ a·x + b`. It joins all entry values and backedges and solves for a safe trip count. An octet contributes up to 255, even when the actual digits are smaller. A fitted byte range also proves the translated address addition. When record writes suggest narrow limbs, the loop checks the actual fields at their first use. A wider row resumes the checked code at that instruction, preserving preceding effects and refusals. [Analysis and fallback](../../../core/design/loop-optimizer.md#proving-word-arithmetic-safe)
3. **Record updates and strict floating point.** A swap can omit fields proved identical on both sides. The C emitter exposes fixed outer loops so Clang can unroll them. Clang can emit a constrained square root for a value that cannot compare less than zero. Unknown inputs retain platform domain-error behavior. There is no implicit contraction, reassociation or weakening of the floating-point environment. [Record identity](../../../core/Vive/Core/Optimize/RecordFields/Exchange.lean) · [Domain proof](../../../core/Vive/Core/SSA/FloatFacts.lean)

## Independent workloads

The [held-out program](../../studies/benchmarks_game/holdout.vive) was written before changing the optimizer. Each row shows prior → current median wall time in **milliseconds**, with 2²⁶ iterations and six rounds in alternating order. The [driver](../../studies/benchmarks_game/holdout.py) computes expected results independently.

| Workload | M5 Max | Xeon |
|---|---:|---:|
| Consecutive IDs | 191.5 → 122.7 | 749.8 → 257.5 |
| Duplicated high ID fields | 191.9 → 129.3 | 759.2 → 238.4 |
| Scrambled IDs | 191.4 → 152.6 | 754.8 → 625.3 |
| Aligned IDs | 188.8 → 125.9 | 765.6 → 253.0 |
| Dense IDs with outliers | 188.8 → 140.3 | 1146.7 → 436.6 |
| Four-row scatter | 126.8 → 125.9 | 146.6 → 147.3 |
| 7-byte window | 183.0 → 134.5 | 580.8 → 312.3 |
| 11-byte window | 269.4 → 226.4 | 694.7 → 332.7 |
| 14-byte window | 344.3 → 276.5 | 813.2 → 389.3 |

The first five workloads perform the same put/get sequence over 8,192 keys with different bit distributions. Scatter updates one floating field in each row and checks the untouched fields and floating bits. Its runtime was effectively unchanged. The windows fold arbitrary text bytes in radix 17 from a nonzero seed. Extra widths exercise empty windows and the transition to checked execution and refusal.

To see how Core decides, run these from the repository root. The decimal fold removes three overflow tests for up to 17 arbitrary bytes. The record example removes five overflow tests with an input bound and one probe of two fields.

```sh
core/.lake/build/bin/vive loops core/tests/integration/ordered_loops/transfers.vive decimal_window
core/.lake/build/bin/vive loops core/tests/integration/objects/storage.vive scale_rows
```

## Where the time went

These smaller experiments isolate costs. Variants that compute the full answer agreed with their peers. The modified inputs and generated C in these experiments are for diagnosis only. Timing differences between experiments can reflect system load.

### K-nucleotide

On a 25 MB input, changing [placement alone](https://github.com/vive-code-lang/vive/commit/dc691c7e86c7c86f10d7383113ce847cb50ca183) took the median from **834 to 589 ms** on M5 and **2,066 to 1,494 ms** on Xeon. Removing proved checks reduced those times to **542 and 1,141 ms**. The combined effect explains most of the full-size gain.

The two longest keys account for most of the remaining gap. The table sums the separate median **milliseconds** to build the 12- and 18-letter histograms. The checksum variants agree on the keys without doing table lookups.

| Experiment | M5 | Xeon |
|---|---:|---:|
| Vive | 365 | 715 |
| C++ | 215 | 344 |
| Vive checksum | 109 | 107 |
| C++ checksum | 103 | 100 |
| Vive, skip redundant equality after matching the full word digest | 365 | 696 |
| Vive, also store only the original key and count (16-byte bucket) | 335 | 655 |

The Vive table uses linear probing. Insertion order interacts with growth. The generator repeats every 139,968 bases, a multiple of both 12 and 18. Each reading frame repeatedly visits a subset of keys before the next frame adds new ones. To perturb the order, we appended one `g` to the first period of the third FASTA sequence, repeated it to the original 12.5 million bases and rewrapped at 60 columns. C++ and Vive agreed on the new input. The 12-letter count stayed at 138,127 distinct keys. The 18-letter count rose by one to 139,883.

| Input and traversal | Probes per key, 12 letters | Probes per key, 18 letters |
|---|---:|---:|
| Standard input, frame by frame | 2.63 | 2.73 |
| One extra base per period | 1.54 | 1.59 |
| Standard input, adjacent windows | 1.54 | 1.59 |
| Standard input, final capacity reserved | 1.52 | 1.57 |

All four finished with 262,144 buckets. These counts cover the candidate search, including vacant buckets and excluding rehashing. On the perturbed input the two-histogram medians favored Vive. They summed to 307 ms versus 404 ms for C++ on M5 and 622 versus 853 ms on Xeon. The performance difference between tables depends heavily on access order.

Reserving 140,000 entries in advance cut the two-histogram time from 363 to 265 ms on M5 and 715 to 465 ms on Xeon in the growth experiment. Growing at half occupancy also helped, but doubled final capacity. The next experiment should let the table use observed probe costs or an available cardinality estimate to decide when to grow. Measure memory and poor estimates alongside time. The application has no baked-in reservation.

### N-body

Median milliseconds for 10 million steps. The [square-root change](https://github.com/vive-code-lang/vive/commit/9e4fab9bc07afe65137c5a54a11f8588322ab879) removed calls to libm in Xeon’s hot loop. The disassembly uses `sqrtsd`. On M5 the original already used hardware square roots.

| Program | M5 | Xeon |
|---|---:|---:|
| Prior | 584 | 817 |
| With range and square-root proofs | 584 | 579 |
| With fixed loops and partial record updates | 311 | 565 |
| Clang C++ | 319 | 526 |
| Clang C++ with strict FP | 354 | 634 |

In a second experiment we kept the new square root and varied only loop structure and field transfers. With both changes off, M5 took 582 ms. Partial transfers alone took 641 ms, the unroll hint with full transfers took 311 ms and the pair took 313 ms. Xeon took 582, 584, 632 and 573 ms respectively. The hint explains the M5 gain. On Xeon the partial transfers avoided the slowdown from unrolling with full transfers. From the prior build to the final build, the program’s machine code increased from 11,144 to 12,836 bytes on M5 and 11,589 to 13,653 on Xeon. Clang still chooses the unroll factor and instructions.

We also compared all 35 state words and the final energy before decimal formatting. The old and new code agreed bit for bit on both machines after 17 steps and 50 million steps of size 0.01, 28,271 steps of 0.0078125 and 93,731 steps of −0.0125. The saved state words also match across the machines.

### Spectral norm

The helper that computes each matrix entry checks its index arithmetic before converting the resulting unsigned word to double. On Xeon, strict conversion of the full unsigned range takes more instructions than conversion of an integer known to fit in the nonnegative signed range.

Median milliseconds at 3,000 rows, seven rounds. The three experimental Vive variants retain the ordered FP operations.

| Index calculation | M5 | Xeon |
|---|---:|---:|
| Rebuilt emitted C | 230 | 690 |
| Check the exact diagonal limit inside the helper | 228 | 675 |
| Guard the whole iteration range, use unsigned conversion | 227 | 577 |
| Same range, convert through a signed integer | 230 | 487 |
| Clang C++ | 224 | 490 |
| Strict Clang C++ | 225 | 644 |
| Rust | 232 | 486 |

For `d = i + j`, the checked product `d*(d+1)` fits exactly when the sum fits and `d ≤ 2³² − 1`. A loop bound `n ≤ 2³¹ − 1` with `0 ≤ i, j < n` proves more. The final index `d*(d+1)/2 + i + 1` fits in a signed 64-bit integer. The conversion then has the same mathematical input and rounding. Both loop variants fall back to the checked helper for larger inputs. The compiler could infer and pass argument ranges across private calls, then use the proved result range for numeric conversions. The proof uses only source ranges. Clang chooses the instructions.

### Fannkuch, π and trees

- **Prefix reversals.** The first version generated a second loop for a proof that holds at every trip count. It increased full Xeon runtime from 37.21 to 38.04 s, slower in all four rounds. The final compiler applies such proofs directly. On the rerun, Xeon took 37.10 s with the fix and 37.38 s with the original compiler. Only the order of three instructions before `memmove` differed. In the reversal itself, merging the checks for the endpoint, addition and range barely helped. Reading the old last element before the swaps and reusing it as the new first element shortened the dependency chain. Applied to the final compiler’s output, this experiment cut the size-11 median from 1.787 to 1.487 s on M5 and from 2.858 to 2.464 s on Xeon. The swaps still occur. A compiler could propagate values through checked permutations.
- **π digits.** At 6,000 digits, grouping the limb checks cut runtime from 123 to 105 ms on M5 and 295 to 233 ms on Xeon. C++ took 87 and 185 ms. Widening C++ limb storage to 64 bits gave 97 and 181 ms. Storage width alone does not explain the Xeon gap. In a separate experiment we recorded whether an append to this one buffer could have introduced a wider limb. This single word of metadata allowed one test at loop entry instead of one per row, keeping 64-bit storage and the original wide path. That took the median from 109 to 100 ms on M5 and 231 to 196 ms on Xeon. Explicitly masking the operands to 32 bits gave 96 and 206 ms respectively. A reusable analysis would tie the range to the owner and discard it at unknown writes or aliases.
- **Binary trees.** At depth 18, returning a success/value pair or using zero for failure in recursive node counting saved little. Replacing iterative destruction with recursion cut runtime from 1.155 to 1.099 s on M5 and 1.374 to 1.267 s on Xeon. Rust took 1.104 and 1.284 s. Recursion loses the bounded-stack property. Keep the iterative path for deep trees when studying cheaper disposal for shallow subtrees.

## Verification and reproduction

The first pass compared [07490d2478](https://github.com/vive-code-lang/vive/tree/07490d247860c262e49da7ccc5c0ff47e426bc81) with [2871370099](https://github.com/vive-code-lang/vive/tree/287137009957b7f89eb1ce404cabf71e6b4e54f9). Both use their own compiler and standard library. The last compiler change is [c7e96e67fa](https://github.com/vive-code-lang/vive/tree/c7e96e67fac6158b12685f18f4c3bd3953529af3). Build the prior executables from the prior checkout, then run the comparison from the final checkout.

```sh
mkdir -p /tmp/vive-prior
for name in binary-trees fannkuch-redux fasta k-nucleotide mandelbrot n-body pidigits regex-redux reverse-complement spectral-norm; do
  ./vive build examples/benchmarks-game --bin "$name" -o "/tmp/vive-prior/$name"
done
```

```sh
./benchmarks/bench study benchmarks-game -- --compare --full --official \
  --previous /tmp/vive-prior --csv /tmp/game.csv
```

Use `--reference-dir DIR` instead of `--official` to reuse local copies of the Game’s sample outputs, as in this run. Each implementation passed the small offline probes and official samples. All 320 observations in the table came from processes that exited zero and agreed byte for byte within each workload. A disconnected Xeon run ended early. The table uses a new complete run.

- Apple M5 Max, macOS 26.7.3 arm64, Apple Clang 21.0.0 and rustc 1.96.0.
- Intel Xeon Platinum 8573C, Ubuntu 24.04.3 x86-64, Clang 18.1.3 and rustc 1.88.0. The full run and diagnostics used logical CPU 32.

Clang compiled Vive and C++20 at `-O3`. C++ used `-ffp-contract=off`. Rust used `-Copt-level=3`. All used the default target without LTO, fast math or extra libraries.

After the timed build, [two integration fixes](https://github.com/vive-code-lang/vive/compare/287137009957b7f89eb1ce404cabf71e6b4e54f9...39a7b90c147dfc2529ad037f1c65549d0a238be9) kept closed, nonfaulting specializations out of caller requirements and restored the module admission rules of draft 341. The 110 public map procedure declarations and 20 type declarations match the original. The integration fixes reproduced all ten executable images on both machines. We compared files directly on macOS and stripped ELF symbols and build IDs on Linux. The last compiler change affected only fannkuch on each machine. The table replaces that entire row, including both controls, with four fresh rounds. The held-out executable matched after both rebuilds. The final [IEEE test driver](../../../core/bench/ieee/check.py) resolves the reference executor’s dependencies through Lake.

Both hosts ran the CPU suite (23 clients), the word, loop, differential and linked-call suites (26 clients), the IEEE boundary checks and the Core conformance suite (270 acceptance and rejection fixtures, 23 bounded oracle inputs, 58 native storage programs and four Rust-host inputs). All exited zero. Additional checks covered 50 Surface map and module tests and sanitizer runs for objects and hash tables. On each CPU, a separate integer oracle checked 10,000 decimal folds and 10,000 record updates, including failures that must leave the caller’s output untouched. We forced all tested map keys to start in the last bucket and checked 1,290 native histories, including injected allocation failures. The M5 run also checked 5,100 disjoint lookup histories.

Build both held-out executables from the checkout containing this report, using the prior compiler for the first and the current compiler for the second.

```sh
probe=benchmarks/studies/benchmarks_game/holdout.py
python3 "$probe" build /path/to/prior-checkout /tmp/probe-prior
python3 "$probe" build . /tmp/probe-current
python3 "$probe" compare /tmp/probe-prior /tmp/probe-current /tmp/probes.csv
```

## Inspect the observations

```sh
python3 scripts/artifacts.py restore word-and-record-loops-20261122 --from release
```

The [private archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/word-and-record-loops-20261122.tar.gz) restores two directories of observations and the diagnostic patches.

| Files per host | Contents |
|---|---|
| `full.csv`, `retime.csv`, `code.csv`, `abi-rebuild.csv`, `final-code.csv` | All process timings, peak RSS, output sizes and executable comparisons. Use `retime.csv` in place of the 16 `fannkuch-redux` observations in `full.csv`. Xeon also has `elf.csv` for comparisons after stripping link metadata and `interrupted.csv` with 48 excluded observations. |
| `held.csv`, `held-long.csv` | Short and long runs of the nine independent workloads. Add `--short` for the first set. |
| `attribution.csv`, `other.csv`, `fan.csv`, `free-fan.csv`, `reverse.csv`, `limbs.csv`, `trees.csv`, `orbits.csv`, `matrix.csv` | Process wall times without the RSS launcher. Each experiment ran one round per variant (two per variant in `free-fan.csv` and `reverse.csv`), rotated the order and compared the complete outputs. |
| `verification.json` | Final test exit codes and summary counts. |
| `states.csv` | Five bodies and the final energy as raw binary64 words. Apply `raw-state.diff` to either revision and pass the `step_bits` column in `STEP_BITS`. |
| `probes.csv`, `growth.csv`, `period.csv` | Time to build one histogram, excluding parsing and reporting. Six, four and three rounds respectively. Separate runs count visited buckets. Key-only comparisons substitute a checksum for table updates. |

The `variants` directory contains diffs against the first measured revision. Apply the C++ and `direct` patches to isolated copies of the original sources. Other patches apply to emitted C. For example, to repeat the reversal experiment from a restored checkout, set `PATCHES` to this directory’s absolute `variants` path, then run from the first measured checkout.

```sh
tmp=$(mktemp -d)
dir=$tmp/fannkuch-redux
./vive build examples/benchmarks-game --bin fannkuch-redux --emit-dir "$dir" -o "$tmp/base"
patch -p1 -d "$tmp" < "$PATCHES/endpoint.diff"
echo 'bool vive_program(void);' > "$dir/program-entry.h"
clang -O3 -std=c11 -fPIC -Icore/runtime -DVV_OS -I"$dir" -pthread \
  "$dir"/*.c core/runtime/{runtime,os,program}.c -lm -o "$tmp/endpoint"
"$tmp/base" 11
"$tmp/endpoint" 11
```

The variants are experiments. None change the examples or enable unchecked arithmetic in the shipped compiler.
