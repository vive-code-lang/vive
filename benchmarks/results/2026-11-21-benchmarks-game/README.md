# Native Benchmarks Game performance

Compact owned storage, in-place map updates and visibility of loop callees reduced the sum of ten median runtimes by **29.9% on M5 Max** and **40.9% on Xeon**. Vive took 4.0% and 5.1% longer than Rust, and 11.2% and 13.8% longer than Clang C++. K-nucleotide has the largest gap on both CPUs.

## Full-size results

Seconds per native process, lower is faster. Each entry is the median of four rounds. The sum gives longer programs more weight. These are comparisons of the [programs and controls in this repository](../../../examples/benchmarks-game/README.md). The Game’s published entries have different implementations and thread counts.

| Program | M5 prior → Vive | M5 C++ | M5 Rust | Xeon prior → Vive | Xeon C++ | Xeon Rust |
|---|---:|---:|---:|---:|---:|---:|
| [binary-trees](../../../examples/benchmarks-game/binary-trees.vive) | 18.501 → 11.854 | 11.548 | 11.884 | 39.923 → 12.812 | 12.404 | 10.724 |
| [fannkuch-redux](../../../examples/benchmarks-game/fannkuch-redux.vive) | 25.715 → 25.365 | 24.330 | 23.827 | 34.938 → 34.721 | 37.281 | 38.485 |
| [fasta](../../../examples/benchmarks-game/fasta.vive) | 2.158 → 2.169 | 2.220 | 2.263 | 4.013 → 3.795 | 3.962 | 3.789 |
| [k-nucleotide](../../../examples/benchmarks-game/k-nucleotide.vive) | 22.495 → 8.107 | 4.650 | 7.587 | 41.837 → 18.079 | 6.512 | 13.319 |
| [mandelbrot](../../../examples/benchmarks-game/mandelbrot.vive) | 8.188 → 8.155 | 8.199 | 7.877 | 16.321 → 16.283 | 15.964 | 16.214 |
| [n-body](../../../examples/benchmarks-game/n-body.vive) | 4.609 → 3.138 | 1.712 | 3.094 | 7.370 → 3.420 | 2.351 | 3.147 |
| [pidigits](../../../examples/benchmarks-game/pidigits.vive) | 1.335 → 0.394 | 0.272 | 0.283 | 1.631 → 0.751 | 0.465 | 0.444 |
| [regex-redux](../../../examples/benchmarks-game/regex-redux.vive) | 1.347 → 1.149 | 1.257 | 1.183 | 2.279 → 1.895 | 1.851 | 1.748 |
| [reverse-complement](../../../examples/benchmarks-game/reverse-complement.vive) | 0.332 → 0.308 | 0.285 | 0.302 | 0.928 → 0.842 | 0.929 | 0.732 |
| [spectral-norm](../../../examples/benchmarks-game/spectral-norm.vive) | 2.985 → 0.774 | 0.766 | 0.774 | 10.940 → 2.081 | 1.475 | 1.444 |
| **Sum** | 87.665 → **61.413** | 55.239 | 59.073 | 160.181 → **94.679** | 83.195 | 90.047 |

The three DNA consumers read a FASTA file. K-nucleotide and reverse-complement read 254,166,745 bytes each. Regex-redux reads 50,833,411. Input preparation is outside each consumer’s clock. The FASTA row measures generation and writing of the larger file.

### Memory

Median process peak RSS in MiB. The medians for the other six programs were under 4 MiB. Tree nodes occupy 16 bytes, down from 56. The same allocation request can use different amounts of physical memory on different systems.

| Workload | M5 prior → Vive | M5 C++ | M5 Rust | Xeon prior → Vive | Xeon C++ | Xeon Rust |
|---|---:|---:|---:|---:|---:|---:|
| binary-trees | 516 → 130 | 130 | 130 | 513 → 257 | 259 | 257 |
| k-nucleotide | 376 → 376 | 506 | 373 | 375 → 375 | 370 | 372 |
| regex-redux | 195 → 195 | 305 | 195 | 148 → 149 | 195 | 149 |
| reverse-complement | 246 → 246 | 500 | 246 | 243 → 243 | 259 | 244 |

## What changed

- [Call planning](../../../core/design/packages.md) gives Clang small shared procedures reached from loops, including strict floating-point helpers. A closed executable without saved state omits scheduler banks. In banked workers a move carries a bank only when allocation identity or a saved word can follow it. Both the call and the metadata swap disappeared from spectral norm’s inner loop.
- [Box](../../../core/std/box.vive) owns an initialized `cell<T>`. An empty variant can use the null representation of a guaranteed cell field. Recursive destruction retains bounded stack use. The [layout rules](../../../core/tests/integration/objects/README.md) cover cycles that need extra continuation storage.
- [HashMap](../../../core/std/owned-collections.md) supports one lookup and a scoped merge of the resident value with a proposal. A checked field exchange preserves the resident key and occupancy. The [k-nucleotide example](../../../examples/benchmarks-game/k-nucleotide.vive) supplies the addition policy. This is the only Game algorithm whose source changed.

We also rebuilt each of the two collection programs with its old storage or update strategy. The middle measurement uses the new compiler, but keeps the old Box module for trees or the two lookups in k-nucleotide. Both programs improved even before adopting the new strategy.

| Smaller input | M5 prior → intermediate → current (s) | Xeon prior → intermediate → current (s) |
|---|---:|---:|
| Trees, depth 18 | 2.015 → 1.344 → 1.148 | 5.072 → 2.761 → 1.776 |
| K-nucleotide, 25 MB | 2.133 → 1.394 → 0.890 | 5.013 → 2.793 → 2.260 |

## What still costs time

These follow-up runs changed one or two choices at a time. Each variant matched the sample and its peers on the measured input. Each round ran every variant once in a separate process. We rotated their order and report medians across three to seven rounds per experiment. Timings from different experiments have different machine conditions. Treat small differences as uncertain.

**Hashing and checked key construction.** K-nucleotide accounts for 3.46 of the 6.17 seconds separating Vive and C++ on M5. On Xeon its 11.57-second gap exceeds the net 11.48-second difference because gains elsewhere offset losses. With a 25 MB input, giving C++ Vive’s word hash raised its median from 0.439 to 0.804 s on M5 and from 0.688 to 1.266 s on Xeon. Vive took 0.824 and 1.916 s. The substitution changes both mixing work and bucket placement. Replacing checked multiply-add with wrapping arithmetic in key construction reduced the Xeon time to 1.628 s. It had little effect on M5. A general next step is to propagate the digit range and the maximum number of loop iterations. A separate map hash policy should account for collision resistance and key distribution.

**Record updates and square roots.** On M5, at 10 million n-body steps, making the five outer iterations explicit reduced Vive from 0.629 to 0.287 s. In strict C++, copying and writing back the body records instead of editing fields raised the time from 0.386 to 0.685 s. A fixed array alone gave no consistent benefit. These experiments point to preserving field-level updates and exposing constant small loop bounds. On Xeon the default executable calls libm for square roots. Compiling with `-fno-math-errno` exposed hardware square roots and cut 0.740 to 0.557 s. Any change to ordinary code generation must preserve the applicable floating-point and error semantics.

**Checked arithmetic.** At 6,000 digits, wrapping arithmetic reduced Vive’s π runtime from 0.121 to 0.098 s on M5 and from 0.261 to 0.171 s on Xeon. Widening the C++ limbs from 32 to 64 bits had little effect. At 3,000 rows on Xeon, wrapping the spectral index reduced 0.607 to 0.532 s. Strict FP raised C++ from 0.438 to 0.548 s. Range analysis over loop-carried values could eliminate provably redundant checks. The shipped programs retain their checked semantics.

**Destruction.** At depth 21, replacing the iterative destructor in generated code with recursive calls saved about 0.7 s on M5 and 0.6 s on Xeon. That accounts for part of the tree gap to Rust on Xeon. The production destructor handles deep inputs without growing the call stack.

## Reproduce

The [prior revision](https://github.com/vive-code-lang/vive/tree/74b5ff87421b733a0ed1d0c53072b7cc7fd1ce68) and [measured revision](https://github.com/vive-code-lang/vive/tree/0301ce5e0b94323555785568e10065b6b0ae7911) each used their own compiler and standard library. Build the prior programs into one directory from a checkout of the prior revision.

```sh
mkdir -p /tmp/vive-prior
for name in binary-trees fannkuch-redux fasta k-nucleotide mandelbrot n-body pidigits regex-redux reverse-complement spectral-norm; do
  ./vive build examples/benchmarks-game --bin "$name" -o "/tmp/vive-prior/$name"
done
```

At the measured revision, run the following command. To use local copies of the official samples, replace `--official` with `--reference-dir DIR`.

```sh
./benchmarks/bench study benchmarks-game -- --compare --full --official \
  --previous /tmp/vive-prior --csv /tmp/game.csv
```

Both runs used single-threaded release builds with default target selection, no LTO and no extra libraries. Clang compiled Vive and C++ at `-O3`. C++ used `-ffp-contract=off`. Rust used `-Copt-level=3`.

- Apple M5 Max, macOS 26.7.3 arm64, Apple Clang 21.0.0 and rustc 1.96.0.
- Intel Xeon Platinum 8573C, Ubuntu 24.04 x86-64, Clang 18.1.3 and rustc 1.88.0. The main comparison ran on logical CPU 32. Diagnostic runs used CPU 72 on the other NUMA node.

The [runner](../../studies/benchmarks_game/compare.py) checked each implementation against the offline probes and the [Game’s official samples](https://benchmarksgame-team.pages.debian.net/benchmarksgame/). All 320 timed executions returned zero with identical bytes for each input on each host. The wall clock includes the memory launcher, startup and I/O. It excludes compilation and output comparison. Shared-host load and allocator behavior vary. For example, the four Xeon Vive tree runs ranged from 11.86 to 14.46 s.

## Saved observations

Restore the [private archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/benchmarks-game-20261121.tar.gz) with `python3 scripts/artifacts.py restore benchmarks-game-20261121`. Each host has five CSV files. Full-size wall times, peak RSS and output sizes are in `observations.csv`. The four follow-up files report process wall times without the memory launcher.

- `experiments.csv` covers hashing, storage width, index arithmetic and strict FP. Apply a matching `variants/*.diff` in an isolated checkout of the measured revision. `cpp-strict` adds `-ffp-model=strict`. `no-errno` adds `--cflag=-fno-math-errno` to Vive. `fixed-noerrno` combines that flag with `fixed-array`.
- `orbits.csv` compares field edits, whole-record copies and explicit outer iterations. `cpp-copy` also uses strict FP. `static-hw` adds the no-errno flag to `static-rows`.
- `attribution.csv` compares prior and current binaries with an intermediate input built by the current compiler. `original-box` uses the prior box module. `two-lookups` uses the prior k-nucleotide source with the current standard library.
- `drop.csv` compares Rust with two rebuilds of the emitted Vive C units. `threaded` follows links in the dead descriptors on one CPU thread. `recursive` calls the emitted node disposer on the child and frees its backing directly.

The variants are diagnostic inputs only. Some drop checked arithmetic, the bounded-stack destructor or math-library error behavior. None are enabled in the shipped code.

## Regression checks

The paired CPU edition at [bd5ba1463c](https://github.com/vive-code-lang/vive/commit/bd5ba1463c46e42f6458ab021cb2ab2f07aa55c9) documents the same implementation. All 23 CPU conformance clients exited zero on each machine, including mixed packages, object layout and allocation. The added object cases and the two collection programs passed AddressSanitizer and UndefinedBehaviorSanitizer on both. The full Core build, 270 Core fixture checks, 58 native storage programs and 16 Chromium reader cases passed on M5. The first concurrent Core conformance run timed out in the counter client. That client and the complete conformance rerun each exited zero. The first Linux CPU run wrote a passing report but its SSH session returned 255. A rerun completed with exit zero.
