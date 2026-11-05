# What the native compiler can decide

Core now emits one portable shuffle for a checked transpose, ordinary wrapping multiplication for signed-product inputs, and ordinary C calls for private workers. The change removes 302 net lines from Core and its C runtime. Of those, 115 were proofs and imports specific to the retired signed-product analysis. The arithmetic theorem and independent native/reference corpus remain. [Arithmetic](../../../core/Vive/Core/SignedProductArithmetic.lean) · [Checked layout recognition](../../../core/Vive/Core/Optimize/Loops/Affine/Transpose.lean) · [Runtime permutation](../../../core/runtime/transpose.h)

## Transposes

Core proves the two rectangular views are disjoint, the complete accesses fit, the destination points are distinct, and skipping the scalar point instructions cannot change a value observed at the exit. C receives two restricted pointers and their byte strides. A complete 8 × 8 tile interleaves groups of one, two and four elements. The backend chooses the machine register width and instructions. Constant-size copies admit unaligned addresses. Edge strips use ordinary copies. The planner charges the transfers and interleaves for complete tiles and the point copies at the edges.

This replaces the Apple/Xeon width dispatch, 152 built-in edge prices and the Xeon cache-set and register-pair policy. The logical tile has eight rows and columns on both hosts. A caller can still supply a profile for the scalar point schedule. A computed store value or observable scalar result keeps the checked point program. Targets without the shuffle builtin use the scalar point schedule. The checked entry guard retains the original refusal continuation. [Planner](../../../core/Vive/Core/Optimize/Loops/Plan.lean) · [C emitter](../../../core/Vive/Core/Native/LoopAffine.lean)

Each cell below gives the geometric mean of paired median **native elapsed time / previous release** for ten fresh rectangles. Each of the two seeds used 13 randomized blocks, changed the source and destination page offsets between blocks, and checked all output bytes. The fresh rectangles were reserved after choosing the lowering. Historical diagnostics are reported separately. [All timings and intervals](transposes.tsv) · [Inputs](rectangles.json) · [Raw blocks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/transposes.json.gz)

| Bytes per element | M5 Max, seeds 523 / 919 | Xeon 8573C, seeds 523 / 919 |
| --- | ---: | ---: |
| 1 | 0.279 / 0.280 | 0.462 / 0.464 |
| 2 | 0.313 / 0.329 | 0.587 / 0.588 |
| 4 | 0.807 / 0.809 | 0.418 / 0.415 |
| 8 | 0.883 / 0.886 | 1.024 / 1.028 |

The eight-byte Xeon tradeoff is measurable. The earlier 320 × 48 diagnostic took 9.7–11.1% longer than the Xeon-specific pair kernel. The 131 × 116 fresh rectangle took 22.6–24.8% longer. On M5 Max, the largest fresh loss was 8.4–9.1% at 131 × 116 with four-byte elements. On the public padded RGBA port, execution took 0.863× / 0.869× on M5 Max and 1.008× / 1.010× on Xeon. Object text for that kernel fell from 3,680 to 716 bytes on M5 Max and from 2,033 to 891 bytes on Xeon. [Object sizes](object-text.tsv) · [Full native suite](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/native.tsv)

## Multiplication and calls

LLVM can recover signed narrow arithmetic from the extension operations already present in the checked program. On Xeon, Clang 18 emitted the same `mul nsw i32`, sign extension and machine multiply for the original and simplified signed-product workers. The four native controls exercised joins, copies, callee writes and negative literals. Both hosts passed 67,250 narrow-word reference and native outcomes. [Signed-product fixtures](../../../core/bench/optimizer/word-narrow/words.vive) · [Treatment samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/treatments.json.gz)

Core still specializes calls when constant arguments simplify the checked graph. It drops the call-site scans for literal loop bounds of 4–8, the forced-inline hint on residual leaves and the general root pressure/duplication quote. A targeted private-loop fixture triggered the old call-site attribute. Its new/old runtime ratios were 1.000 on M5 Max and 0.996 on Xeon.

Two structural boundaries paid for themselves. A nonrecursive export with multiple scalar results benefits from fusing the worker into its result-commit wrapper. Dropping the root hint cost 31–34% on the M5 AV1 Surface header and 20–22% on WavPack in the initial trial. A storage-relocation helper that succeeds only after growth is worth keeping out of its caller. Letting Clang inline it made a deque fill take 2.64–2.69× on M5 Max and 1.89× on Xeon. The final lowering keeps those two decisions and passes ordinary call placement to the downstream compiler. [Placement comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/alternatives.tsv)

The short byte-order implementation also earned its place. Handing the complete span to libc took 1.22× the existing M5 time across the key treatments. Applying the M5 short-word routine to Xeon improved the synthetic mean but made the public early DocID mismatch take 1.14–1.22×. The released byte comparator retains its qualified target paths. [Treatment samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/treatments.json.gz) · [Public corpus comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/alternatives.tsv)

## Compile time and qualification

Across 17 M5 Max compiler inputs, median new/old time was **0.991× / 1.001×** for the isolated optimizer and **0.944× / 0.960×** for complete command-line C export. The isolated C worker construction and rendering phase measured 0.980× / 0.989×. These are compiler times. The tables above measure native execution. [Compiler cells](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/compiler.tsv) · [Raw compiler observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/compiler.json.gz)

Both native seeds passed all 44 release workloads on both hosts. No workload took at least 5% longer in both seeds with both per-seed 95% intervals above one. All 64 normal comparison exports reproduced from the Xeon SDK. Both hosts passed the loop and host integration tests and the Lean declaration audit. GCC on Xeon also passed the affine integration checks, including big- and little-endian layouts, odd edges, short-buffer refusals and observable scalar exits. The runtime table includes Clang C++ and Rust controls. [Native samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-llvm-lowering/native.json.gz) · [Toolchains and revisions](conditions.json)

To repeat the layout comparison, use built Core SDK directories for `$before` and `$after`. Select an output folder on the target host and use `--flag=-mcpu=native` on Apple Silicon.

```sh
cases=benchmarks/results/2026-11-03-llvm-lowering/rectangles.json
python3 -m benchmarks.studies.core.range_planning.word_transpose prepare "$out" "$before" "$after" --cases "$cases"
python3 -m benchmarks.studies.core.range_planning.word_transpose measure "$out" "$out/results.json" --cases "$cases" --cc clang --flag=-march=native --seed 523 --blocks 13
```
