# Cost of running the native suite

## One native case

The ordinary quick start builds the case's native driver and three libraries, checks its outputs and times eight balanced blocks. Both hosts began with the current Core compiler already built. On this run, `./benchmarks/bench run compact-mixed --quick --out "$OUT"` took **1.57 s on the Xeon Platinum 8573C** and **8.22 s on the Apple M5 Max**. [Measured checkout](https://github.com/vive-code-lang/vive/tree/a25ef68ca42213323bc8b14fd9a54aacc9882e2c) · [Both hosts' toolchains, timings and witnesses](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/workflow/2113/developer-quick-start.json.gz)

With those products already built, `./benchmarks/bench run compact-mixed --quick --built "$BUILD" --out "$OUT"` took **0.256 s on Xeon** and **0.306 s on M5** for the same three arms and eight balanced blocks. The Xeon run used `--cpu 76`. [Both command receipts and all 16 blocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/workflow/2113/cached-compact.json.gz)

Running `./benchmarks/bench diagnose compact-mixed --out "$OUT"` produced the Vive, Clang C++ and Rust disassemblies in 0.095 s on Linux and 0.317 s on macOS. The command `./benchmarks/bench replay compact-mixed --built "$OUT" --arm rust --calls 8 --seed 71` returned checksum `9689079785657621856` on both hosts in 0.056 s on Linux and 0.073 s on macOS. All 19 module tests passed in 1.35 s on Linux. The Mac ran the same target in 2.42 s, passing 18 tests and skipping one Linux-specific fixture. The Mac replay and module target used the later runner at `391587a8d`. [Commands and prerequisites](../../../README.md)

The prepared Core stereo peak study ran its four PCM shapes and five roles in 1.38–1.53 s on Xeon. Recursive activation kept its 45 fault positions and took 0.45–0.49 s. Four compiler-export instruction controls took 3.01 s on four available physical cores and 9.47 s on one. Each study retains its expanded observations. [Source controls, operation counts and phase measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/workflow/2113/core-prepared-controls.json.gz)

## Complete 2,113-input run

Both hosts built 477 drivers and 1,908 native libraries from the same clean suite checkout. Each checked 8,452 arm/input combinations and timed 33,808 arm intervals using four balanced blocks, a 0.15 ms target and seed 20261102. All 2,113 one-call output witnesses also agreed across hosts. The pre-unification and post-unification Core compilers were already built. [Suite revision](https://github.com/vive-code-lang/vive/tree/79e571d68426041a134a46443de326d126839cd0) · [Qualification and tool versions](2113/qualification.json)

| Phase in seconds | Xeon Platinum 8573C | Apple M5 Max |
|---|---:|---:|
| Prepare portable inputs | 4.14 | 16.15 |
| Build the native products | 170.28 | 138.26 |
| Verify all four arms | 1.73 | 426.58 |
| Time every input | 47.19 | 81.81 |
| Generate the report | 0.11 | 0.06 |
| Total from preparation through report | 223.45 | 662.87 |

Linux built on CPUs 48–55 and timed on CPU 92 with sibling 93 reserved. The initial sparse checkout omitted tracked inputs for 95 kernels. The successful run used the complete suite checkout. The Mac used 16 build jobs and the Darwin scheduler. Per-input wall times include driver startup, calibration and all four timed arms. [All 4,226 case/host timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/workflow/2113/case-times.tsv.gz) · [Two-seed native comparisons](../native-catalog/README.md)

## Earlier 2,098-input run

Both hosts ran all 477 kernels and 2,098 input histories from a clean checkout of the shared repository. Each built 477 drivers and 1,908 native libraries, verified 8,392 arm/input combinations, and recorded 33,568 observations with four balanced blocks, a 0.15 ms target and seed 20261102. All four arms agreed on every input within each host. The one-call witnesses matched across hosts for 2,096 inputs. The original WavPack and document-ID drivers delegated their input permutation to the host C++ standard library. The qualification data retains the two differing witnesses for `wavpack-sign` and `defradb-docid-early`. [Measured checkout](https://github.com/vive-code-lang/vive/tree/2111e68287823bb787db1cbd37ab21f5eb4eb4b4) · [Qualification data](qualification.json)

| Phase, seconds | Xeon Platinum 8573C | Apple M5 Max |
|---|---:|---:|
| Prepare checked C and controls | 2.34 | 10.03 |
| Compile and link native products | 37.66 | 78.03 |
| Verify all four arms | 1.41 | 415.42 |
| Time all inputs | 43.94 | 86.15 |
| Render the report | 0.10 | 0.09 |
| Total with both Vive compilers ready | 85.45 | 589.73 |

The Xeon used 28 build jobs, Clang 18 and Rust 1.97.1. Timing used CPU 92, with its sibling CPU 93 observed separately. The M5 used 16 build jobs, Apple Clang 21 and Rust 1.96.0. macOS scheduled the measurement processes. The per-host tool versions and flags are in the qualification data.

The Mac also built both frozen Vive compilers from source in parallel. That took 180.14 s including one 8.29 s retry after Lean failed to write a module. Total time from that bootstrap through the report was 769.86 s. The Linux run reused both compilers. Earlier independent Linux builds took 85.75 s and 138.36 s respectively. A separate Mac control exercised automatic recovery of an older, unloadable compiler executable. Relinking both compilers took 3.03 s at the default target and 2.46 s at an explicit target. Both valid caches were then reused, and two concurrent preparations succeeded. [Darwin compiler cache observations](darwin-compiler-cache.json)

## Cost of one input

These times include driver startup, calibration and all four timed arms. The benchmark report separately gives nanoseconds per operation, such as a packet, resident visit or comparison. The table below uses milliseconds of wall time to run the input. [All 4,196 case/host timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/workflow/case-times.tsv.gz)

| Host | Median | 95th percentile | 99th percentile | Maximum |
|---|---:|---:|---:|---:|
| Xeon | 14.14 | 51.05 | 136.52 | 386.97 |
| M5 | 30.63 | 76.27 | 231.13 | 722.25 |

## First use and repeated checks

The verifier loads each kernel/arm library once, then forks an isolated child for each input. In the 2,092-input control, this reduced driver launches from 8,368 to 1,904 with identical checksums. The median Linux verification time fell from 4.38 s to 1.64 s over three warm runs. On the Mac, stock/grouped times were 30.91/8.94 s in one order and 31.16/8.98 s in the reverse order.

Loading a freshly linked Mac library remained expensive. A three-kernel experiment separated process launch, library loading, symbol lookup and the marked call. Across its 12 libraries, median `dlopen` time was 1116.6 ms on first use and 0.294/0.187 ms on two repeats. The first check of all 2,092 inputs at the earlier revision took 419.65 s on the Mac. The 2,098-input first check above took 415.42 s. The loader measurement identifies the phase with the cost. Its operating-system cause remains open. [First-use verification issue #248](https://github.com/vive-code-lang/vive/issues/248)

## Building the frozen compilers

On Xeon, the first heap check took 177.55 s to build both compilers from empty caches and run the measured operation. The list check reused those compilers and took 1.32 s. With its actors ready, each public study took about 0.53 s. The older compiler declares a Lean module prerequisite that Lake 4.19 could otherwise schedule twice. Building that prerequisite before `nativeC` took 0.273 s in a warm older tree. With a missing 341,104-byte module and an existing executable, the same build restored the module in 0.674 s and emitted the original 14,755-byte heap C unit. The newer compiler needs one Lake invocation, which took 0.136 s when warm. [Build invocations and measured phases](2113/frozen-compiler-bootstrap.json)

## Reproduce

Set `before` and `after` to checkouts of the two compiler revisions below and use the measured suite checkout to reproduce these inputs. Each phase has its own output directory. The Linux measurement also passed `--cpu 92` to the timing command.

```sh
./benchmarks/bench prepare --before "$before" --after "$after" --jobs 16 --out /tmp/vive-inputs
./benchmarks/bench check --prepared /tmp/vive-inputs --jobs 16 --seed 20261102 --out /tmp/vive-built
./benchmarks/bench run --built /tmp/vive-built --blocks 4 --sample-ms 0.15 --seed 20261102 --out /tmp/vive-smoke
./benchmarks/bench report /tmp/vive-smoke/results.json
```

Use a case ID on `prepare` for a short edit-and-measure loop. Use the two-seed paired comparison for conclusions about compiler and library performance. The earlier 2,092-input workflow and its phase times are also preserved in the qualification data. [Pre-unification compiler](https://github.com/vive-code-lang/vive/tree/b5df8260c36f9208b1617c1a51c9fc84aace0bed) · [Post-unification compiler](https://github.com/vive-code-lang/vive/tree/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd) · [Paired native performance](../native-catalog/README.md)

The four replacement inputs subsequently matched across both hosts, including the two whose original one-call witnesses differed. [Deterministic corpus and paired reruns](../diagnostics/portable-corpus-order/README.md)

With the 2,113-input products cached, the representative stdlib command ran 277 kernels in 23.22 s on the Xeon and 46.80 s on the M5 Max. The earlier 2,098-input run took 22.96 s and 30.58 s respectively. Both used eight 1-ms paired blocks per kernel. [Command, complete block witnesses and timings](../evidence/workflow/stdlib-quick.md)
