# Core optimizer and standard-library policy qualification

This release compares [Core and stdlib 24f0a2b27](https://github.com/vive-code-lang/vive/commit/24f0a2b27c528c097a24ce8fd556d4c719e04ecb) with [the previous release e4c1f3dd8](https://github.com/vive-code-lang/vive/commit/e4c1f3dd8ab932bb077f5b9e8b613fef5c342756). Both arms use their own production library and runtime. The C++ and Rust controls, inputs, driver and output checks are shared. The [design](../../../docs/research/optimization-policy.md) describes the decisions exposed by the optimizer.

All 32 native before arms use the retained C output of `e4c1f3dd8`. The M5 compiler baseline was built from that release. The Xeon compiler baseline was built from [`746b666c5`](https://github.com/vive-code-lang/vive/commit/746b666c566d7f344e1c73863883458a6179d339). A Git comparison of the two Core trees found one changed file, `core/design/loop-optimizer.md`. The compiler, runtime and stdlib sources match. [Build provenance](conditions.json)

## Native execution

Each runtime cell gives the range of the two seeds’ median paired after/before ratios. A ratio of 0.75 means the new code took 25% less time. The control columns give after/C++ and after/Rust, each the median across the two seeds. Execution starts at the compiled entry point. Each of the 44 workload shapes has an independent output witness.

| Workload | M5 after/before | Xeon after/before | M5 vs C++ / Rust | Xeon vs C++ / Rust |
|---|---:|---:|---:|---:|
| Reserved owning vector | 0.96–0.97 | 0.72 | 0.91 / 0.96 | 0.90 / 0.98 |
| Growing owning vector | 0.96–1.04 | 0.89–0.90 | 0.89 / 0.96 | 0.79 / 0.97 |
| Owned mixed UTF-8 | 0.66–0.68 | 0.63 | 0.55 / 0.81 | 0.91 / 0.71 |
| Surface AV1 header | 0.77 | 1.00 | 1.36 / 1.20 | 0.94 / 0.80 |
| WavPack sign fields | 0.75 | 0.78–0.79 | 1.18 / 1.18 | 0.86 / 1.10 |
| PNG Paeth row | 0.75–0.76 | 0.84 | 0.87 / 0.86 | 1.01 / 1.16 |
| Escaped H.264 NAL | 0.47–0.53 | 0.29–0.30 | 0.29 / 0.08 | 0.36 / 0.06 |
| Overlapping Regolith matches | 0.29–0.31 | 0.66–0.68 | 0.30 / 0.29 | 0.39 / 0.43 |
| Early DocID mismatch | 1.14–1.16 | 0.96–0.97 | 0.85 / 0.85 | 0.80 / 0.91 |
| Late DocID mismatch | 1.07–1.08 | 0.77–0.80 | 1.15 / 1.15 | 1.08 / 1.15 |
| Wrapped deque growth phase | 0.99–1.01 | 0.99 | 5.38 / 1.33 | 2.80 / 1.28 |

[All 44 cases, times per call and per unit, controls and paired intervals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-optimization-policy/native.tsv) · [Target and toolchain versions](conditions.json)

A reserved owning vector can avoid mandatory default stores when the program overwrites them. AV1 and WavPack exercise demand through private calls and fitted physical reads. PNG keeps four independent recurrence values across the row. H.264 stops at the first candidate byte. Regolith copies a repeated period from completed output when the distance spans an element. A shorter distance retains the original element-wide load before its store. The decoder case contains 96-byte matches at four distances. These measurements cover those operations inside the supplied ports.

Cases with at least 5% longer median execution in both seeds and both 95% intervals above one were M5 Max `defradb-docid-early` 1.143–1.157×, M5 Max `defradb-docid-late` 1.065–1.077×, Xeon 8573C `btree-split-midpoint` 1.080–1.082×. Intervals are per case and seed. The full table also includes variable or smaller movements.

## Compilation and emitted size

The isolated optimizer and C-worker clocks run in process over 15 compiler inputs. Complete export starts a new process and includes parsing, checking, specialization, optimization and C rendering. Each cell below is the range of the two seeds’ medians across inputs. Downstream Clang compilation begins with the emitted C.

| Time after/before | M5 Max | Xeon 8573C |
|---|---:|---:|
| Isolated optimizer | 1.025–1.030 | 0.987–0.994 |
| C-worker lowering | 1.038–1.049 | 1.041–1.046 |
| Complete C export | 0.928–0.952 | 1.017–1.030 |

[Individual compiler inputs, milliseconds and intervals](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-optimization-policy/compiler.tsv) · [Per-analysis microseconds and witnesses](stages.tsv) · [Clang compilation and object text for all 32 kernels](downstream.tsv)

**M5 Max.** Among the five timed Clang compilations, the largest median after/before ratio was 1.120–1.153× for `std_primitive_utf8_owned`. The largest object-text increase across all kernels was `std_btree_bulk` (13,468 → 14,660 bytes). The largest decrease was `db_docid_v5` (1,604 → 1,528 bytes).

**Xeon 8573C.** Among the five timed Clang compilations, the largest median after/before ratio was 1.177–1.198× for `std_primitive_utf8_owned`. The largest object-text increase across all kernels was `png` (5,869 → 8,646 bytes). The largest decrease was `db_regolith_match` (1,417 → 1,081 bytes).

Fresh-owner analysis ran in 1.79–1.97 µs on M5 and 5.16–5.38 µs on Xeon in its positive compiler case. The owner fixture observes one elidable allocation.

Channel-recurrence analysis ran in 7.43–8.49 µs on M5 and 17.58–20.00 µs on Xeon in its positive compiler case. The recurrence witness counts the carried values and expressions in one selected loop. The two positive inputs were timed separately from the 15-input comparison. [Positive cases and whole-pass ratios](positive.tsv)

The optional profile reader initially linked Lean elaboration dependencies into the command-line compiler. On M5 the intermediate executable was 144,616,704 bytes and median full-export time rose about 60%. Replacing that dependency with the small TSV reader produced a 44,988,560-byte executable, compared with 43,847,520 bytes in the previous release. The isolated pass clock and the new-process clock exposed different costs.

## What the policy experiments decide

The alternative implementations ran through the same exported call and normal checksum. Development treatments hold the generated region or library policy under study fixed while varying one physical choice. Their raw times have a separate table from the release comparison.

- **M5 Max tiles.** The portable release selected width 8 on the padded transpose. In the seven-width treatment, width 8 took 1.15–1.16× the fastest measured time (width 32). The cache/register geometry model leaves measurable target-specific error here.
- **Xeon 8573C tiles.** The portable release selected width 8 on the padded transpose. In the seven-width treatment, width 8 took 1.97–2.01× the fastest measured time (width 2). The cache/register geometry model leaves measurable target-specific error here.
- **Byte ordering.** The complete first word settles many early mismatches. A word loop and the operating system’s comparison routine change rank with the common-prefix length and CPU. The portable implementation compares one fitted word before calling the native routine on the rest. The early, equal and late treatments retain each alternative.

The sort study changes the insertion leaf and earned repair allowance together. It times the child sort and separately counts comparisons and moves. Each family spans six lengths and five input orders. The table shows the geometric mean of median time divided by the best tested leaf on each input, giving each shape equal weight.

| Target and family | Leaf 8 | Leaf 16 | Leaf 32 |
|---|---:|---:|---:|
| M5 Max word | 1.059 | 1.042 | 1.088 |
| M5 Max expensive comparator | 1.038 | 1.094 | 1.232 |
| M5 Max owning element | 1.048 | 1.035 | 1.122 |
| Xeon 8573C word | 1.114 | 1.026 | 1.030 |
| Xeon 8573C expensive comparator | 1.007 | 1.122 | 1.393 |
| Xeon 8573C owning element | 1.065 | 1.022 | 1.033 |

The library retains a shared leaf of 16. The expensive comparator favors 8 on both CPUs. A different comparator cost or payload can justify a different library policy. [Sort corpus and counters](sort.tsv) · [Region treatments](treatments.tsv) · [Reproduce the sort study](../../studies/stdlib/order_crossover/README.md)

## Correctness and scope

The frozen corpus contains 1,831 source files. All 9,259 previously successful C exports and 5,149 Rust exports remained available. The candidate produced 9,260 C exports and 5,149 Rust exports. Eight more frozen inputs were admitted. One checker fix establishes that borrowing a cell preserves its scalar index. Existing C headers, provider headers and Rust bindings matched. A second pass exercised the current library sources through 69 importers. On Linux, Clang 18 and GCC 13 compiled all 1,328 distinct new C units at both `-O2` and `-Os`. Rust 1.88 compiled all 183 distinct new Rust units at `-C opt-level=2`. [Corpus and qualification records](qualification.json)

Both Lean builds audited 9,956 public declarations. The paired specs exercised 226 positive/rejection fixtures, 23 bounded oracle inputs, 47 native storage programs and four native Rust host programs. The allocator-injection fixtures distinguish uninitialized memory, sparse observed defaults, branch-local writes and refusal. The loop tests checked 1,596 normal transfer/loop frames, 800 profile-selected C/Rust outcomes, 810 independent, dependent and refusing channel frames, and 923 safe Rust reads. An independent address/undefined-behavior sanitizer oracle checked 24,288 periodic and sub-element overlap traces in both directions. Both CPUs passed 212,992 complete floating-point result, errno and exception-state comparisons.

The UTF-8 differential corpus exercised 1,378,204 inputs, including 918,743 protected-edge cases. It compared validity, error position and width with Rust 1.88. The owned construction checks also exercised 38,575 owning calls and 1,636 injected allocation denials. Z3 checked the LLVM emitted for the standalone eight-byte predicate for all 64-bit inputs against the [RFC 3629 grammar](https://datatracker.ietf.org/doc/html/rfc3629#section-4), including undefined LLVM operations. The reference and native tests exercise the surrounding scanner and ownership transitions.

The owning deque ran 4,842 histories with 89,586 original owners, 176 setup refusals and 19 subsequent allocation refusals. Linux sorting and selection replay covered 1,380 word sorts, 3,264 owning-sort histories and 4,232 owning-selection histories. The two owning suites recorded 112,256 and 161,136 original-owner observations respectively, including callbacks that refuse after moving elements.

## Reproduction

Run the benchmark driver against the prepared products to repeat the native comparison. Build both revisions first. Set `before` and `after` to their repository roots and `report` to this results directory. Prepare the same workload list against each release so the before arm uses its original standard library. All 44 shapes exist in both revisions. Give the compiler study built Core directories for both revisions. Linux measurements used CPU 6. Apple measurements used normal macOS scheduling. Each native seed used 16 shuffled paired blocks with a 2 ms sampling target. The compiler study used eight measured pairs and eight in-process rounds. The intervals are the runner’s two-sided 95% sign-test intervals.

```sh
mkdir -p "$out"
awk -F '	' '$1=="m5" && $2=="20261102" {print $3}' "$report/native.tsv" > "$out/cases"
xargs "$after/benchmarks/bench" prepare --before "$before" --after "$after" --out "$out/prepared" < "$out/cases"
xargs "$before/benchmarks/bench" prepare --after "$before" --out "$out/released" < "$out/cases"
for product in "$out"/released/kernels/*
do
  cp "$product/after.c" "$out/prepared/kernels/$(basename "$product")/before.c"
done
./benchmarks/bench check '*' --prepared "$out/prepared" --out "$out/build"
for seed in 20261102 7112026
do
  ./benchmarks/bench run '*' --built "$out/build" --out "$out/native-$seed" --seed "$seed" --blocks 16 --sample-ms 2
  ./benchmarks/bench study core-indexed-range-planning -- --stage loops --phase costs --all-cases \
    --before-core "$before/core" --core "$after/core" --seed "$seed" --report "$out/compiler-$seed.json"
done
```

The compressed native, compiler, downstream and treatment JSON files preserve the timed blocks. The TSV files expose the decision-level comparisons. The development treatments include experimental generated C. The native table uses the normal released compiler and library sources.
