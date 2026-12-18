# Range planning costs

Use the loop study when a change to an optimizer pass affects compilation time. Start with the complete C export, then time the loader and exporter separately on the same input. For runtime in the generated worker, use a [native suite case](../../../README.md).

## Compare two compiler checkouts

Build each checkout with `./dev build` using its pinned Lean toolchain. Run the commands from the repository root, with the two built Core directories as arguments. `--stage loops` selects the loop fixtures. Omitting `--stage` selects the [historical indexing experiment](#indexed-range-planning) and prepares its original compilers.

```sh
./benchmarks/bench inputs ffmpeg
before=/path/to/before/core
after=/path/to/after/core
work=$(mktemp -d)
./benchmarks/bench study core-indexed-range-planning -- --stage loops --list-cases
./benchmarks/bench study core-indexed-range-planning -- --stage loops --phase compiler \
  --before-core "$before" --core "$after" --case pcm --report "$work/compiler.json"
./benchmarks/bench study core-indexed-range-planning -- --stage loops --phase export-stages \
  --before-core "$before" --core "$after" --case pcm --cache "$work/tools" --report "$work/stages.json"
```

The [runner](loops.py) gives both compilers the same fixture. It discards the warm-up pair and balances arm order across eight measured pairs. `--full` uses 32 pairs and selects every fixture when you omit `--case`. The report identifies the compiler revisions, seed and case. Each `cells` entry includes the median of the paired after/before ratios and a 95% interval. A ratio below one means the candidate took less time. In `observations`, trial zero is the warm-up and `ns` is nanoseconds per operation.

| Phase in the report | Where the clock starts and stops |
| --- | --- |
| `complete-c-export` | Starts a fresh `nativeC export` process, sends C to the null device and waits for exit. |
| `source-load` | Loads and checks source in a warmed Lean process. |
| `loaded-c-export` | Emits C for an already loaded graph. The witness counts bytes of C. |
| `source-to-c` | Loads source and emits C in the same warm process. |

The `compiler` command records the first row. The `export-stages` command records all four, each with its own timing window. Compare the paired ratios by phase to locate a change. A complete export includes process startup and excludes Clang. The [typed-program comparison](../../../results/2026-12-02-typed-programs/README.md) uses this process boundary.

To inspect why a compiler selected a recipe, request its C target directly. In this example `pcm_packet` is the export root and `pcm_16_ll` is the helper whose plan you inspect.

```sh
core/.lake/build/bin/vive loops benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive \
  pcm_packet --proc pcm_16_ll --target c --json
```

Other experiments in this directory use particular optimizer interfaces. Choose the issuer revisions from the linked report when replaying them.

| Question | Recipe |
| --- | --- |
| How much time did each part of the loop planner take? | [Unified loop planning](#unified-loop-planning) |
| How often did the range solver run? | [Indexed range planning](#indexed-range-planning) and [instruction counts](#diagnosing-complete-exports) |
| Which bounds and scalar comparisons did the pass prove? | [Unsigned distance analysis](#unsigned-distance-analysis), [word identity](#checked-word-identity) and [scalar SSA](#checked-scalar-ssa) |
| Which transpose tile performed best on the target CPU? | [Tile calibration](#calibrating-transpose-tiles) and [word transpose comparisons](#word-transpose-comparisons) |

## Unified loop planning

For the original pass and decision profiles, use the driver and compilers from the [unified loop study](../../../results/2026-11-03-unified-loops/README.md) or the [policy study](../../../results/2026-11-03-optimization-policy/README.md). The `pass`, `costs` and `all` phases build `LoopStages.lean` against the historical storage planner. The `decisions` phase requests both C and Rust reports. At Core revision `6110b25923`, the storage planner has a different interface and `vive loops` supports the C target. Use the [compiler and export-stage clocks](#compare-two-compiler-checkouts) with that revision.

The pass clock times the shared optimizer on an admitted, specialized export graph. The worker clock times C body rendering from its prepared lowering. The complete-export clock launches `nativeC` and writes the generated source to the null device. Clang compilation and generated-program execution are separate measurements. The candidate reports whole-export literal-input and callee-effect costs. Per-procedure clocks isolate topology, scalar facts, recipes, ordered and lane plans, affine schedules and plan selection. A recorded instance name distinguishes an inspected helper from its export root. The reserved constant-hash case follows the actual private `policy_find` worker and counts its fitted metadata and occupied-cell proofs.

Use `--case fresh-owner` to time a joined allocation whose defaults can be omitted. Use `--case channel-recurrence` to time the single instantiated scan worker that carries the independent channels. The stage witness counts the selected allocation or the carried values and expression terms, respectively.

From the historical checkout, pass the Core trees for its measured revisions.

```sh
./benchmarks/bench study core-indexed-range-planning -- --stage loops --phase pass \
  --before-core /path/to/before/core --core /path/to/after/core \
  --case pcm --case checked-lanes --case planar --report /tmp/loop-clocks.json
./benchmarks/bench study core-indexed-range-planning -- --stage loops --phase decisions \
  --before-core /path/to/before/core --core /path/to/after/core \
  --all-cases --report /tmp/loop-decisions.json
```

Measure the downstream compilers from the build directory produced by a four-arm native suite run. The script reports executable text for every object. For each requested case it repeats the original Clang, Clang++ and rustc invocations with object-only output in balanced order. Linking and native execution have their own measurements.

```sh
python3 benchmarks/studies/core/range_planning/artifact_costs.py --built /tmp/vive-native-run \
  --case opt-byte-range-sum --case ffmpeg-sobel-fused-row --report /tmp/vive-artifact-costs.json
```

Use `--full` for 32 paired observations, or `--case` to inspect one loop. The acyclic, nested, many-loop and irreducible controls expose compile costs as loop structure changes. Native workload cases retain the actual PCM, guarded-sum, Sobel, planar and IDCT procedures. Compare native runtime with `./benchmarks/bench run` against the two Vive compilers, Clang++ and Rust.

Use `--case row-dispatch --phase compiler` to measure a chain of loops
selected by element width and shift. `visit` applies `(a[i] >> k) ^ b[i]` to
each whole cell. The selected byte layout scales the element index `i`.
A bound that holds on a backedge
may be missing on entry. Searching the backedges first can make export
many times slower without proving another access. Compare emitted C
and proof coverage when changing predecessor order.

Use `--case byte-prefixes --phase compiler` to measure bounds analysis
shared by several loops. Separate counters sum progressively longer
prefixes of one byte view. Compare the export time and generated C.
Disabling `difference-bounds` removes the repeated solver work from
both builds, giving a control for other compiler costs.

The decision phase reads the normal `vive loops` report from each unified compiler. For the pre-cutover baseline `794e55638`, it builds the historical observer against that revision's own modules. Its rows identify candidate producers and original PCs, including candidates considered during worker construction or rendering. Its export status and byte count come from the normal target preparation. The unified report records which competing candidates the target selected.

The stage clock also isolates fresh-owner default analysis and channel-recurrence discovery for the requested worker, and call specialization and demanded bits for its reachable graph. A stage's witness counts selected allocation sites, carried values plus projected terms, priced sites plus residual instructions, or narrowed loads plus folded branches respectively. Record a zero witness when the analysis runs and safely finds no transformation. These stage samples are distinct from the complete optimizer, loaded native export, downstream compilation and execution clocks.

## Indexed range planning

The indexed pass records memory-access sites in a checked procedure and
solves a byte-range rule only when it can justify an access. The whole-compiler clock includes process
startup, loading imports, checking the input, all compiler passes, C
generation and process exit. The pass clock checks the input before its timer
and measures repeated calls to `Range.select` on those checked procedures.
A third observer uses GDB to count actual calls to `Range.Rule.solve` during
ordinary exports and compares their C output with an uninstrumented run.

Run the small comparison with a prepared Lean 4.19.0 toolchain on Linux.

```sh
./benchmarks/bench study core-indexed-range-planning
./benchmarks/bench study core-indexed-range-planning -- --list-cases
./benchmarks/bench study core-indexed-range-planning -- --stage shipping --phase pass --case png_crc
./benchmarks/bench study core-indexed-range-planning -- --phase solves --all-cases
./benchmarks/bench study core-indexed-range-planning -- --stage first --phase all --full
./benchmarks/bench study core-indexed-range-planning -- --stage indexed --phase all --full
./benchmarks/bench study core-indexed-range-planning -- --stage shipping --phase all --full
./benchmarks/bench study core-indexed-range-planning -- --history
```

The default exports DefraDB's real byte comparator and times the eight-scan
pass input. It starts one warm-up process and two measured processes per
arm for each operation. The short pass retains the full checked program and
runs 32 rounds. The full comparison restores all original round counts,
22 compiler inputs with 24 pairs each and eight pass inputs with 16 pairs
each. There are 60 warm-up and 1,312 measured children in each original
capture. Select a writable `--cache`, add `--prepare-only` to build the two
compiler and pass programs in advance, and use `--cpu` to select a physical
core. The optional GDB observer uses the Linux x86-64 exit ABI. Use
`--artifacts DIR --report FILE` to retain its console traces and the complete
process/semantic witnesses.

Both original treatments use the exact `c2220fc0a8` compiler. The first
patch filters out unusable proofs and numbers every instruction. The indexed
patch gathers only memory accesses, tests backedges on the instruction array
and skips a solver call when that storage/index pair has no eligible site. The source-built pass observer and
scan generator come from `05d439b83`. For `--stage shipping`, the same
source roots go through the pre- and post-unification compilers at
`b5df8260c` and `c6014b6e7`. Twenty complete compiler inputs keep the historical
source and omit the retired storage import where present. The DefraDB
cursor and limit exports use their published c601 typed call-frame wrappers
and matching imported helpers. Their old wrappers reuse a moved-out owner
slot as an integer, which the unified checker refuses. Supply prepared compiler trees with `--before-core` and `--core`.
Each tree needs its Lean sources, matching runtime, `.lake/build/lib/lean`
and `nativeC` executable to link the pass observer.

`--history` regrades both original 1,372-child captures, including every
published table quantity for all 60 compiler/pass cells. The original
median paired candidate/parent ratio across the eight pass inputs was
0.5685 for the first treatment and 0.4965 for the indexed treatment. Across
the 22 complete compiler processes it was 1.0090 and 0.9987. For the
32-procedure generated scan, indexing reduced actual solve entries from 64
to 32 with byte-identical emitted C. The original records capture initial
process affinity. Fresh rows also record sibling CPU ticks. The pass timer,
whole-process clock and debugger count answer separate questions.

## Calibrating transpose tiles

Generate ordinary checked Core exports for the training and held-out shapes. Move the prepared directory to the target to measure the same exports with its deployment compiler. The driver checks every output element and interleaves candidate widths in shuffled blocks. It measures useful output points and excludes compilation from the clock.

```sh
study=benchmarks/studies/core/range_planning/tiles.py
python3 "$study" prepare /tmp/vive-tiles
python3 "$study" measure /tmp/vive-tiles --cc clang --flag=-march=native --report /tmp/target.json > /tmp/target.tsv
```

Use `--flag=-mcpu=native` on Apple Silicon. On Linux, `--cpu N` pins timing after the parallel build. The study varies scalar block sizes inside the checked export and reports their relative runtimes.

Each training shape is normalized to its fastest measured legal width. The fitter minimizes the worst observed relative time within each edge class. The two static tile-stop expressions determine the class independently. Held-out shapes and the FFmpeg suite case are excluded from fitting. These rates can be supplied in a deployment profile for scalar point tiles. `vive loops --target c --json` reports the point tile width and whether the C backend can express the copy as a lane permutation.

## Diagnosing complete exports

`--phase instructions` measures the entire nativeC child, a no-argument
startup control and named checker/optimizer entries with Callgrind. The
`slot-mask` stage compares post-unification Core with a source control
that collects presence bits in a UInt64 for frames up to 64 slots. Use
`--seed` for an independent case order within each balanced AB/BA trial.

```sh
./benchmarks/bench study core-indexed-range-planning -- --stage shipping --phase instructions --case owned_set
./benchmarks/bench study core-indexed-range-planning -- --stage slot-mask --phase instructions --case owned_set
./benchmarks/bench study core-indexed-range-planning -- --stage slot-mask --phase compiler --full --seed 7112026
```

[Complete original and frozen comparisons](../../../results/2026-11-02-history/evidence/optimizer/indexed-range-planning.md)

## Unsigned distance analysis

Compare prepared Core revisions on the same normalized checked procedure. The isolated clock times the shipping bounds planner and counts proved accesses. It supplies every indexed access as a demand. The production pipeline first removes sites already handled by cheap checks. For revisions with the shared solver, the report also records projected CFG edges and worklist visits. Historical issuers report their own proved sites and leave unavailable counters empty. The complete-export clock includes startup, checking, optimization and rendering and uses matched executable layouts.

The cases cover tagged record widths, a joined margin, two chained scalar guards, the real PNG row-copy helper, a branch-selected loop limit, and a loop whose initial 4,096-byte margin can run out. The last case measures widening and must retain the exit check.

```sh
./benchmarks/bench study core-indexed-range-planning -- --stage distance \
  --before-core /path/to/baseline/core --core /path/to/candidate/core \
  --cache /tmp/vive-distance --seed 20261102 --report /tmp/vive-distance-a.json
```

Repeat with a different seed. The short run uses eight balanced pairs per cell. Use `--full` for 32 pairs, `--case png-copy` to select the application control, and `--phase pass` or `--phase compiler` to isolate a clock. On Linux, `--cpu N` pins the measurement process and its children.

The [shared difference solver comparison](../../../results/2026-11-02-difference-solver/README.md) retains the proof coverage, both clocks and native qualification. The [earlier distance study](../../../results/2026-11-02-distance/README.md) records the per-candidate implementation at its original revisions.

## Checked word identity

Use the same paired runner with `--stage identity` to compare word propagation across two built Core revisions. The native pass clock loads and checks each source and prepares call effects before timing. Each iteration runs the production word pass and counts the comparisons in its output. The compiler clock times a complete C export with matching executable layouts.

```sh
./benchmarks/bench study core-indexed-range-planning -- --stage identity \
  --before-core /path/to/before/core --core /path/to/after/core \
  --cache /tmp/vive-identity --full --seed 20261102 --report /tmp/identity.json
```

`record-field` and `png-copy` measure the copy-free path. `record-copy-join` tests a remaining-length guard forwarded through two branches. `selected-copies` compares two words whose original sources can differ across the join. `av1-header` measures the FFmpeg port’s sized OBU reader with real calls, copies and error exits. Use `--case NAME --phase pass` for a short iteration.

The [M5 Max comparison](../../../results/2026-11-02-word-identity/README.md) retains both seeds, optimizer decisions and native qualification.

## Checked scalar SSA

Use `--stage ssa` to measure scalar SSA construction and word optimization. For the isolated clock, an SSA compiler reconstructs a checked procedure from its coalesced frame before running the word pass. A frame-based compiler runs its word pass on the admitted procedure. The complete-export clock runs the public compiler from source. The cases cover record and PNG helpers, copies and joins, call refusal, loop-carried values and the DefraDB SHA-256 compression loop.

```sh
./benchmarks/bench study core-indexed-range-planning -- --stage ssa \
  --before-core /path/to/baseline/core --core /path/to/candidate/core \
  --cache /tmp/vive-ssa --full --seed 20261102 --report /tmp/vive-ssa.json
```

The [M5 Max cutover measurements](../../../results/2026-11-03-checked-ssa/README.md) include both seeds, a PNG admission profile, the full gap-decision ledger and native qualification.

The [Core compile-time comparison](../../../results/2026-11-03-core-compile-time/README.md) repeats the nine workloads after optimizing SSA construction. Its width sweep holds the number of writes per word constant. Use it when changing how Core looks up a scalar definition. The native probe prints total construction time in nanoseconds and instructions per procedure.

```sh
python3 - <<'PYTHON'
from pathlib import Path
from benchmarks.studies.core.pass_actor import build
source = Path("benchmarks/studies/core/range_planning/WideClock.lean")
build(Path("/tmp/vive-wide-clock"), Path("core"), package="wide_clock",
      module="WideClock", program="wideClock", source=source.read_text(), lake="lake")
PYTHON
/tmp/vive-wide-clock/.lake/build/bin/wideClock 2048 16
```


## Word transpose comparisons

The paired comparison exports both SDKs normally and asks the candidate SDK for each legal scalar width. It times all treatments on the same input and output addresses within a block, then draws new page offsets. The byte oracle checks the entire output, including both odd edges. The full release run used Linux Clang 18 on a Xeon 8573C.

```sh
python3 -m benchmarks.studies.core.range_planning.word_transpose prepare /tmp/words /path/to/before/core /path/to/after/core
python3 -m benchmarks.studies.core.range_planning.word_transpose measure /tmp/words /tmp/words.json --cc clang --flag=-march=native --cpu 6
```

The C loop report sets `shuffleTile` when a checked rectangle admits an eight-by-eight permutation. The reported `width` is the scalar fallback. The native compiler chooses the instructions for the shuffle.
