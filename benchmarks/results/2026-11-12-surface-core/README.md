# Checked Surface programs through Core and Clang

Apple M5 Max, macOS arm64, Apple Clang 21.0.0. The CRC suite build records its Rust and C++ toolchains. All native times below exclude compilation. Input construction, qualification, and artifact retention are outside timed calls. [Samples and witnesses](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-workbench-20261112.tar.gz)

## Exact unsigned shift

| Workload | Implementation | Core export process, ms | Clang compile/link process, ms | Native call, ns |
| --- | --- | ---: | ---: | ---: |
| Variable count | inline | 24.93 | 59.58 | 0.980 |
| Variable count | library | 25.93 | 59.97 | 0.976 |
| Constant zero | inline | 25.10 | 57.91 | 0.849 |
| Constant zero | library | 25.06 | 60.00 | 0.862 |

Each row is the median of 31 paired observations following warm-up. The Surface input and ordinary Core library caller use the same public scalar ABI. Each native observation times two million calls and checks invalid counts, high-bit loss and output preservation independently. The ordinary call supports explicit library clients. The measurements give no reason to add an IR opcode. Surface keeps its existing operator lowering, nominal result checks and failure order. All 24 previously frozen numeric cases matched their independent observations through the new Surface probe in both lowering modes.

## Reusing range facts

The native observer runs analysis and comparison queries 200 times per observation on an already admitted and optimized procedure. The normal/forced medians in microseconds were 0.40/12.50 for shift-by-zero, 3.98/3.90 for the checked join and 0.90/24.56 for the PNG row. Forcing analysis found three comparisons on the shift, one at the join and none on PNG. The join already needed a certificate for its byte store. Native emission only consumes a certificate that was already scheduled. The inspector can explicitly solve for other sites and display earlier guards or definitions.

On the join, enabled/disabled C was 922/955 bytes and Clang produced identical objects. Across 25 directly exportable benchmark kernels the emitted C was identical with word-guard folding enabled or disabled. The PNG and planar swscale control objects were identical as well. The first swscale screen showed a timing difference between these identical products; the reverse-seed interval included parity. The samples measure run-to-run variation for these identical objects. A slot copied *before* a check can still lack a bound on its separate home at a later join. That case stays checked.

## Whole-message CRC-32

| Bytes | Surface bit loop | Core bit loop | Portable Core stdlib | Surface to portable stdlib | Native Core stdlib | Surface to native stdlib | Portable C++ | Portable Rust |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 63 | 6.112 | 6.141 | 0.293 | 0.271 | 0.077 | 0.078 | 1.002 | 1.025 |
| 1472 | 6.107 | 6.120 | 0.240 | 0.239 | 0.084 | 0.082 | 1.753 | 1.793 |
| 65536 | 6.111 | 6.121 | 0.224 | 0.227 | 0.089 | 0.089 | 1.768 | 1.770 |

Units are ns per byte on the existing 63-, 1,472- and 65,536-byte CRC workloads. Source is the [team’s whole-message implementation](https://github.com/vive-code-lang/vive/blob/31f9e46f6d1b09e6c2c9e188cd081b857136d1e9/surface/tests/algorithms/crc32/candidate.vive). Every arm sees the same bytes and fixed whole-message initial/final convention. The authored bit recurrence and the optimized portable library are separate comparisons. The accelerated provider runs the ARM CRC instructions. The C++ and Rust columns use their portable controls. The raw samples also include controls with the native provider. Each arm passes the independent polynomial check before sampling. The separate 16 lawful-provider histories include three invalid windows; the two scripted provider refusals have their own oracles.

## DefraDB host ordering

Over the 36 stable ordering histories, the accessor, direct-field and captured-root policies took 12.80, 12.70, 9.73 ns per decision, respectively. The native Rust caller constructs the qualified tape once and times the generated C through the public binding. Each observation covers 40,000 trips through the same tape. Medians use 19 counterordered observations after warm-up. A separate replay on prebuilt units measured 14.12, 14.22 and 10.89 ns in the same order. Both field policies passed their independent Reference and native replays. The separate changing-getter histories passed on the safe and raw host routes. Reusing an explicit capture and issuing another host read have observably different semantics; the captured policy opts into the former. The clock covers individual decisions on the frozen tape.

The first host replay found an unloadable cached macOS declaration executable. A fresh link with `MACOSX_DEPLOYMENT_TARGET=14.0` and serial Core builds restored it. A concurrent Lake rebuild also interrupted one early numeric replay. The reported 48 observations come from the completed serial rerun. The Lean certificate for branch selection uses the existing reference-machine bounds theorem. Native C, Clang, and the host adapters remain outside that proof.

## Replay

```sh
./dev build
./benchmarks/bench study core-exact-shift
./benchmarks/bench study core-exact-shift --entry keep
./benchmarks/bench study core-exact-shift --bounds core/tests/integration/checked_optimizer/accesses.vive guarded_byte
./benchmarks/bench study surface-crc32
./benchmarks/bench study surface-ordering-decisions
python3 scripts/artifacts.py restore core-workbench --from release
```
