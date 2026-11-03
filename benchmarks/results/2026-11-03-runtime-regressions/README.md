# DocID comparison, B-tree splits and transpose tiles

Three changes in Core recover the previous release's M5 Max DocID and Xeon 8573C B-tree regressions and reduce transpose time on both hosts. The full native suite ran 44 cases on each host with two seeds. No case took at least 5% longer in both seeds with both per-seed 95% intervals above one. [Full suite](native.tsv) · [Original regressions](../2026-11-03-optimization-policy/README.md)

## Native execution

Each cell gives the two median elapsed-time ratios for the new compiler over release `24f0a2b27`. Lower is faster. Each seed uses 16 randomized blocks with a two-millisecond target per arm. Both Vive versions, Clang C++ and Rust produced the same workload checksums. The full table includes nanoseconds per call, paired ratios against all three controls, and sign-test intervals. [Raw M5 Max blocks](native-m5.json.gz) · [Raw Xeon blocks](native-xeon.json.gz) · [Hosts, toolchains and revisions](conditions.json)

| Workload | M5 Max | Xeon 8573C |
| --- | ---: | ---: |
| DocID, early mismatch | 0.851 / 0.919 | 1.006 / 0.999 |
| DocID, late mismatch | 0.878 / 0.871 | 0.990 / 1.006 |
| B-tree midpoint split | 0.974 / 0.985 | 0.909 / 0.874 |
| Padded RGBA transpose, 192 × 128 | 0.891 / 0.868 | 0.524 / 0.517 |

A separate three-version comparison included the pre-regression compiler `e4c1f3dd8`. Against that version, the M5 Max early DocID case took 1.006× / 0.907×, the late case took 0.957× / 0.966×, and the Xeon midpoint split took 0.999× / 0.972×. Those measurements include the complete call and its input validation. In the three-version table, `candidate` is the fix, `after` is the regressing release and `prior` is the pre-regression compiler. [Focused comparison](focused.tsv)

## What changed

**Byte ordering.** The C backend can share validated host range endpoints when one endpoint participates in multiple alias checks. At low reuse, the winning instruction sequence depends on the target. The calibrated Apple lowering shares the endpoints and compares short equal prefixes in fixed-size blocks. Long matches go to libc. Ordering still comes from the first differing byte. On Xeon, the final key comparison and the two-input record reader both produced byte-identical executable sections to the previous release. [Host admission](../../../core/Vive/Core/Native/HostABI.lean) · [Byte-order implementation](../../../core/runtime/vive_core.h)

**Short loops.** The B-tree split exercises scans whose trip count depends on where they find a separator. Comparing generated alternatives isolated the cost of testing for four iterations and retaining two copies of the loop. A counted unit-stride loop that needs only safe word motion and has no specialization or span guard now takes the shared motion path. It keeps one loop body. The same rule applies to ordinary Core procedures, including other stdlib traversals. [Loop selection](../../../core/Vive/Core/Optimize/Loops/Ordered.lean)

**Affine transposes.** The optimizer recognizes an element copied between views with exchanged contiguous axes from checked memory accesses and SSA value flow. It prices cache-line traffic across adjacent tiles and the relative cost of the actual C lowering. Measurements distinguish each element width, tile width and the four combinations of partial rows and columns. Target profiles can set or override rates. Other affine kernels retain their own cost model, and all selected schedules go through dependence and access checks. The port now selects width 32 on M5 Max and 2 on Xeon, compared with 8 in the previous release. Unknown C targets use the larger measured price of the two targets for each candidate. [Calibration tool, profiles and replay commands](../../studies/core/range_planning/README.md) · [Cost calculation](../../../core/Vive/Core/Optimize/Loops/Plan.lean)

## How far the results carry

- The tile prices were fitted on 13 shapes at four element widths. The five held-out shapes at four widths and the FFmpeg port were excluded. Across the 20 held-out comparisons per CPU, selected times averaged **1.009× the fastest measured legal width on M5 Max** and **1.096× on Xeon** (geometric means). The worst cases were 1.076× and 1.747×. The Xeon outlier was a 320 × 48 transpose of eight-byte elements, where both releases selected width 4 and width 2 was faster. On the 19 shapes per CPU where the previous selected width was measured, the new selection averaged 0.798× and 0.907× the previous time. The 342 calibration C exports reproduced from the qualified compiler. [Every held-out choice](tiles.tsv) · [M5 Max calibration](calibration-m5.json.gz) · [Xeon calibration](calibration-xeon.json.gz)
- The key controls varied length from 1 to 4,096 bytes, mismatch position, alignment and equality. Across 48 cases, the geometric mean over the previous release was 0.934× on M5 Max and 1.008× on Xeon. The largest M5 Max loss was 1.322× for a late mismatch at 63 bytes. An alternative that called libc as soon as the suffix exceeded one more inline block moved the loss to shorter keys and raised the geometric mean to 0.962×. Prefix distribution and host library costs still matter. [Key and tree controls](heldout.tsv)
- The tree controls covered five sizes and three split or append histories. The geometric means were 0.990× on M5 Max and 0.926× on Xeon. On each host, the independent map/set qualification included 1,140 normal observations, 3,008 setup refusals and 144 checks of the original tree after refusal. Byte-order reference checks compared every tested mismatch and prefix against list order. The loop and host integration suites also passed on both hosts.

## Compilation cost

The isolated optimizer on 17 compiler inputs took a median **1.005× / 1.003×** on M5 Max. Complete Core-to-C export took **0.917× / 0.922×**. Separately, the median Clang object-compilation ratios over five kernels were **1.003× / 1.001×** on M5 Max and **0.989× / 0.992×** on Xeon. The object table includes all 32 kernels and leaves the untimed compile cells empty. [Per-input compiler clocks](compiler.tsv) · [Downstream compile time and text sizes](downstream.tsv)
