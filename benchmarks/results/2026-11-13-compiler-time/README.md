# Vive compiler time on Apple M5 Max

The baseline is `5ce25d490`. The implementation is `6decdf43b`. The baseline stage-clock binary was built at `7274efb3a`. The compiler sources and stage harness match `5ce25d490` exactly. Both ran on the same Apple M5 Max with Lean 4.19.0, Python 3.12.13 and Apple Clang 21. Compile times measure the Vive toolchain through C emission unless a row includes the native package build.

## Cold compilation and incremental builds

| Workload | Before, ms | After, ms | Reduction |
|---|---:|---:|---:|
| Export all 36 benchmark kernels with fresh processes | 1122.8 | 675.1 | 39.9% |
| Clean four-package reader build | 270.78 | 208.20 | 23.1% |
| Edit and rebuild the private ranker helper | 236.96 | 188.06 | 20.6% |
| No-op reader build | 46.99 | 46.67 | 0.7% |

The catalog covers 117 runtime shapes through 36 distinct compiler exports. Each of nine randomized paired blocks launched the shipping exporter separately for every kernel and captured its C output. The file cache was warm. Each clean package build used a new cache and was followed by a no-op build. The helper-edit study alternated the source change across 24 paired blocks and checked the winning row after every link. Each edit rechecked one procedure and rebuilt one object. Package wall time includes the Python driver, Clang and the linker.

The standalone C exporter uses Vive’s existing depth-first traversal to order groups of mutually recursive calls. This removed its dependency on the Lean compiler initializer. Its executable fell from 140.0 to 45.0 MiB. Package commands reuse idle Core workers across admission, planning and C emission. A cache hit starts no Core worker.

## Warm compilation

| Warm Core export | Before, ms | After, ms | Reduction |
|---|---:|---:|---:|
| Guarded four-byte read | 0.129 | 0.123 | 4.2% |
| Paired loan traversal | 0.859 | 0.825 | 3.9% |
| H.264 grouped prediction | 7.184 | 6.975 | 2.9% |
| DefraDB HTTP request | 13.130 | 12.667 | 3.5% |
| SHA-256 finalization | 3.067 | 2.936 | 4.3% |
| PNG row encoding | 4.740 | 4.613 | 2.7% |
| DefraDB ranker | 2.689 | 2.612 | 2.9% |
| Affine transpose | 0.749 | 0.713 | 4.8% |
| Standard-library CRC32 | 2.721 | 2.650 | 2.6% |

The four in-process clocks measure source loading, declaration elaboration, Core checking, and optimization plus C rendering. Across nine procedures their geometric-mean time reductions were 9.0%, 6.5%, 2.7% and 2.8% respectively. Total time fell 3.5%. The candidate was faster on the geometric mean in 16 of 16 paired blocks. The stage clock consumes every generated unit and checks the output byte count. [Stage clock](../2026-11-03-checked-ssa/ExportClock.lean)

| Frontend workload | Before, µs | After, µs | Reduction |
|---|---:|---:|---:|
| Surface scalar declaration | 362.3 | 353.0 | 2.6% |
| Surface imported outcome helper | 748.4 | 720.6 | 3.7% |
| Surface record snapshots | 635.7 | 609.6 | 4.1% |
| Surface mixed record outcomes | 3628.7 | 3398.9 | 6.3% |
| Numeric frontend, six example programs | 349.0 | 311.3 | 10.8% |

The Surface clock loads and checks the source modules, builds the public API and emits Core. The numeric frontend clock checks and emits C for all six example programs. Both use 16 paired blocks of repeated compilation inside fresh Python processes.

## Generated programs

| Compiled package operation | Before, ns | After, ns |
|---|---:|---:|
| Direct read | 2.362 | 2.367 |
| Guarded read | 2.365 | 2.362 |
| Two-field rank | 15.641 | 15.978 |
| Sixteen-field rank | 104.255 | 104.539 |

Runtime is the median time per read or ranking decision at `-O3` without ThinLTO. Each arm has 24 blocks per workload, with eight million reads or 500,000 ranking decisions per block.

All 36 catalog kernels emitted byte-identical C. The eight package C units, bounds remarks and both linked libraries’ disassemblies matched. Ten representative exports also emitted identical Clang `-O3` arm64 assembly. Both compilers passed the independent 99-case read oracle. Core tokenization matched on 260,687 lines from 2,980 tracked programs. Surface token locations and diagnostics matched on 1,042 tracked inputs and ten lexical edge cases, and the four measured Surface programs produced identical APIs and Core. All 512 directed graphs on three vertices matched an independent check of mutual reachability and component order. The Core proof audit checked 10,125 public theorem declarations.

## Reproduction

The archive contains raw paired samples, output comparisons, correctness receipts, the source probes and timing scripts. Restore it with `python3 scripts/artifacts.py restore compiler-time-20261113 --from release`. Run `python3 benchmarks/results/2026-11-13-compiler-time/summarize.py` to recompute the tables. [Raw measurements](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/compiler-time-20261113.tar.gz)

To repeat the timings, build `nativeC` and `packageCore` at both revisions. Place the baseline commands in `WORK/before` and build each native stage clock from its own Core checkout using the retained `build-clock.py WORK/ARM`. From the implementation checkout, run `compare.py WORK build` and `compare.py WORK time`, then `catalog-time.py WORK prepare` and `catalog-time.py WORK run`. Put the full baseline Git ID in `WORK/base` and use `git archive` to extract baseline `surface/compiler` and `experiments` into `WORK/surface-before` and `WORK/numeric-before` for their retained drivers. Set `CC` to the native Clang and run `package-fresh.py WORK` plus the maintained helper-edit study.

```sh
python3 benchmarks/studies/core/compiler_exports/package_boundaries.py \
  --compare 5ce25d490716da5623b8bf240efe4319eeee84e1 WORK/before/packageCore --work WORK/packages \
  --seeds 9281 20261112 --blocks 12 --calls 8000000 --decisions 500000
```
