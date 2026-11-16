# Native Surface frontend

The baseline is [`357e1f213`](https://github.com/vive-code-lang/vive/commit/357e1f21343e527fad9361569a3654a19cde0374). The candidate is [`2683810d2`](https://github.com/vive-code-lang/vive/commit/2683810d20b751708e51167339f39c92450e88ea). The M5 Max used Apple clang version 21.0.0 (clang-2100.4.1.1). The Xeon Platinum 8573C used Ubuntu clang version 18.1.3 (1ubuntu1). The same input files, public fingerprints and native interfaces were used on both revisions.

## Compile and rebuild time

Median milliseconds from 11 interleaved before/after pairs. Each trial randomizes the workloads and which compiler goes first. The Mac was a shared development machine during this run. The package workload uses two logical packages, a borrowed byte reader and a private Surface policy. Each cold build checked four procedures and compiled three objects. A no-op checked and compiled zero. A private-body edit checked and compiled one.

| Fresh command or package build | M5 before → after, ms | Xeon before → after, ms |
|---|---:|---:|
| Standalone Paeth check | 164.85 → 40.42 | 73.16 → 40.77 |
| Standalone API | 161.14 → 41.04 | 74.10 → 41.31 |
| Standalone lowering to Core | 166.72 → 42.59 | 77.49 → 41.90 |
| Imported module API | 167.92 → 42.94 | 74.15 → 41.87 |
| Tagged module through Core check | 62.75 → 24.69 | 106.61 → 41.24 |
| Tagged module through Core C export | 62.53 → 25.87 | 107.41 → 40.76 |
| Framed stdlib Core check | 24.99 → 26.15 | 41.71 → 42.52 |
| Framed stdlib Core C export | 24.67 → 26.85 | 43.37 → 44.94 |
| Package cold build | 319.38 → 295.60 | 256.85 → 224.42 |
| Package no-op | 179.79 → 170.03 | 77.66 → 66.32 |
| Package private-body edit | 298.90 → 272.63 | 223.72 → 179.04 |

## Isolated frontend cost

Milliseconds inside the running compiler to reread and check the source graph, excluding process startup. The workload grows independently in two directions. The first adds unrelated typed functions to one module. The second adds independently imported modules to one root.

| Checked input | M5 Python → Lean, ms | Xeon Python → Lean, ms |
|---|---:|---:|
| 8 procedures | 0.653 → 0.150 | 1.549 → 0.289 |
| 32 procedures | 1.682 → 0.339 | 4.065 → 0.773 |
| 128 procedures | 5.951 → 1.146 | 13.629 → 2.608 |
| 2 imports | 0.620 → 0.201 | 1.322 → 0.253 |
| 8 imports | 1.704 → 0.533 | 3.234 → 0.572 |
| 24 imports | 5.510 → 1.450 | 8.505 → 1.458 |

Across the measured range, increasing the procedure count 16× increased the native check time 7.7× on M5 Max and 9.0× on Xeon 8573C. Increasing the import count 12× increased it 7.2× on M5 Max and 5.8× on Xeon 8573C. These finite samples establish the cost over this size range.

## Framed frontend cost

The timed section begins with the source files in memory and ends after parsing and lowering them to located Core instructions. No Core admission, native planning, Clang or program execution occurs inside this clock. The one-module workload contains 129 independent procedures from the production corpus. Each of seven interleaved blocks records 13 warmed iterations per compiler.

| Parsed and lowered input | Located Core lines | M5 before → after, ms | Xeon before → after, ms |
|---|---:|---:|---:|
| Stdlib byte ranges and its imports | 200 | 0.125 → 0.196 | 0.300 → 0.539 |
| 129 production procedures | 1,803 → 1,746 | 2.283 → 4.542 | 4.765 → 9.189 |

The framed frontend was already native before this change. It previously lowered each framed statement block directly. The common frontend now builds a typed module, checks contracts, effects and control flow, then lowers the checked functions. The isolated cost roughly doubled on both processors. The per-process check and export measurements above include tool startup and Core admission.

### Framed frontend recovery

At [`554c5cd7a`](https://github.com/vive-code-lang/vive/commit/554c5cd7a9a92f0033077e47ccb84f44a6b597c2), the frontend collects the physical signatures once. Each worker parses, checks and lowers its own group of procedures, then the compiler checks the shared call graph. Tokens and located instructions are built directly from the source. Private parameters that require inference across procedures still use the shared solver.

Median warm parse-and-lower time in milliseconds, with 11 interleaved blocks of 19 samples per revision on each CPU. All three builds used the same files. The two unified builds produced the same 200 and 1,746 located lines.

| CPU and input | Before unification | At cutover | After fix |
|---|---:|---:|---:|
| M5 Max, stdlib byte ranges | 0.120 | 0.185 | 0.119 |
| M5 Max, 129 production bodies | 2.062 | 4.053 | 1.865 |
| Xeon 8573C, stdlib byte ranges | 0.297 | 0.521 | 0.268 |
| Xeon 8573C, 129 production bodies | 4.785 | 9.235 | 3.627 |

On the small M5 input the median paired block ratio was 1.009 against the pre-unification frontend. That difference is within the variation between runs. Package rebuilds were measured separately with the same private-body edit as above. The before/fixed medians were 298.9/272.6 ms on M5 and 214.1/171.5 ms on Xeon. Each edit rechecked one procedure and rebuilt one object. The Xeon fresh framed CLI export, which includes startup and Core code generation, took 41.6/44.1 ms. The isolated improvement is too small to explain that whole-command difference.

The independent native harness passed all 219,309 observations per CPU. All 134 procedures and all 85 buildable public callers produced identical machine text to the cutover on each target. Twelve caller roots still require external providers. [Raw clock samples, package measurements and native results](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-framed-recovery-20261116.tar.gz)

## Native execution

Medians are ns/call. Each pair calls the same native C ABI on the same 256-input tape. The runner alternates before/after order and reverses library load order for half the trials. The ordinary tape uses legal inputs. The boundary tape includes short buffers, large integers and refused values. Four independent oracles checked 4,697 inputs on each CPU, including error exits and output preservation.

| Actual native call | Tape | M5 before → after | Xeon before → after |
|---|---|---:|---:|
| FFmpeg Paeth | typical | 1.710 → 1.268 | 4.019 → 3.149 |
| FFmpeg Paeth | boundary | 1.232 → 1.136 | 3.132 → 2.574 |
| DefraDB stream action | typical | 0.941 → 0.940 | 2.986 → 2.949 |
| DefraDB stream action | boundary | 1.233 → 1.231 | 2.799 → 2.811 |
| Stdlib byte extent | typical | 0.944 → 0.940 | 2.673 → 2.645 |
| Stdlib byte extent | boundary | 0.963 → 0.996 | 2.708 → 2.699 |
| Mixed packet client | typical | 2.111 → 2.186 | 14.219 → 14.364 |
| Mixed packet client | boundary | 2.504 → 2.418 | 10.592 → 10.429 |

The native Paeth predictor removed redundant bounds checks on values widened from the octet domain. On M5 its text shrank from 124 to 96 bytes. The comparable packet client writes a forwarded result straight into its caller’s output. Its candidate text matches all 296 baseline bytes on M5 and the full ELF text section on Xeon. The two other direct entries also have identical machine text on each CPU.

Held-out M5 input tapes sampled uniform bytes, locally correlated values, constant/flat regions, and invalid caller inputs. On the pinned artifacts the separate-library ratios in this independent sample were 0.74×, 0.73×, 0.84×, 1.00×, in that order. The longer 66-pair separate-library repeat measured 0.73×, 0.85×, 1.01× on uniform, flat and refused inputs. All input tapes passed the independent value/refusal oracle.

The earlier M5 placement experiment used a separate pair of shared libraries with the same fix. With the two functions in separate shared libraries, a native repeat measured 1.15× baseline time on legal samples and 1.14× on refusals. Keeping both in one library and varying link order and alignment yielded ratios of 0.82–1.01 on uniformly distributed bytes, 0.79–0.99 on low-contrast inputs, 0.91–1.06 on flat inputs, and 0.97–1.20 on refusals. The qualifying before/after artifacts, the held-out native driver, input distributions and build layout are distinct experiments. The packet’s separate-library controls in that run were 1.005× and 1.007×.

## Production framed procedures

The original production-lift corpus includes scalar exits, byte buffers, rejected inputs and callers that inspect retained arguments on both edges. Machine-code comparisons operate on each object's CPU instruction section. Each procedure and each tape was timed independently. The cohort ratio below is the median of the 134 procedure-level median paired ratios, with equal weight per procedure.

| CPU | Procedures with identical machine text | Compiled public callers with identical text | Actual observed inputs | Small-tape after / before | Boundary-tape after / before |
|---|---:|---:|---:|---:|---:|
| M5 Max | 134/134 | 85/85 | 219,309 | 1.000× | 1.000× |
| Xeon 8573C | 134/134 | 85/85 | 219,309 | 1.000× | 1.000× |

Twelve further caller roots require external host providers and were outside the standalone caller image on both revisions. Both pinned builds, compile and rebuild drivers, warm scaling probes, paired native drivers and full framed qualification exited 0 on both machines. The separate Linux process, file store, sealed query, selected file I/O, provider staging and native build profile tests passed all 51 cases with zero skips.

[Reproduce the study](../../studies/core/surface_frontend_cutover/README.md) · [Download the raw measurements and independent probes](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-frontend-cutover-20261116.tar.gz). Restore the packet with `python3 scripts/artifacts.py --from release restore surface-frontend-cutover-20261116`.
