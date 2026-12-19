# Core compiler export costs

Choose the clock that covers the part of the build you changed. A completed shared library includes checking, planning, native compilation and linking. A single `nativeC export` ends when the compiler finishes writing C. An application call starts after loading the library. These boundaries answer different questions.

| Question | Driver and observation |
| --- | --- |
| How do address checks scale with the number of borrowed inputs? | [Host binding costs](#host-binding-costs) measure emitted C, native text, compiler CPU and CPU per bind. |
| Does admission repeat work across imports? | [Package graphs](package_graphs.py) count checked units and compiler requests after manifest resolution. |
| How far does a private edit propagate? | [Native package graphs](#independent-packages) count replanned exports and rebuilt objects from a cold build through successive helper edits. |
| Does passing many fields to a generic helper make checking expensive? | [Wide calls](#wide-calls) compare a chain of updates with a shared failure exit to one where each update always succeeds. |
| Does moving a helper between Surface and Core change its callers? | [Mixed packages](#place-a-procedure-across-a-package-boundary) measure build time, linked text and calls under several dependency arrangements. |
| How much does a cross-package read cost? | [Library builds](#follow-an-edit-through-compilation-and-linking) and [translation-unit controls](#attribute-runtime-to-a-translation-unit) measure calls to the linked worker. |
| Did the planner change the cost of emitting one C export? | [Loop-planning clocks](../range_planning/README.md#compare-two-compiler-checkouts) separate fresh process time from loading and emission. |
| How did a particular compiler revision perform on the original applications? | [Historical export profiles](#historical-compiler-profiles) retain source revisions, request boundaries and instruction counts. |

Build the compiler with `./dev build` from the repository root. With Python 3.11+ and Clang available, these two small runs exercise policy admission and the first native rebuild. The driver writes JSON to stdout and builds the fixture in temporary storage.

```sh
python3 benchmarks/studies/core/compiler_exports/package_graphs.py policy diamond 4
python3 benchmarks/studies/core/compiler_exports/package_graphs.py native fanout 2 --edits 1
```

For the fan-out run, compare the counts in `samples` at `edit: 0` (cold) and `edit: 1` (first helper edit). `checked`, `planned`, `optimized` and `objects` locate the work that repeated. `wall_seconds` measures elapsed time through publication of the linked library. Use a larger graph and multiple edits to measure scaling.

To isolate checking and publishing call summaries, add `--admit-only`.
Doubling the export count reveals work repeated across all callers even
when only one body needs checking. Compare CPU time and peak RSS as well
as elapsed time. On Linux, `cpu_seconds` includes child processes and
`peak_bytes` is the largest individual process RSS. The `check` phase
stops before C generation, native compilation or execution.

```sh
python3 benchmarks/studies/core/compiler_exports/package_graphs.py native fanout 256 --admit-only --edits 2
```

## Compare package builds

Use [paired builds](paired_builds.py) when the compilers need different
source syntax. Each checkout supplies its own package generator. The
running study checks both libraries with one set of [export probes](package_graphs.py),
including overflow and the output slot on refusal. From the repository
root, set the four paths to the two source checkouts and their installed
`vive` commands. This short run exercises both edits and an unchanged build.

```sh
CC=clang ./benchmarks/bench study core-paired-builds -- \
  --before "$BASELINE_TREE" "$BASELINE_VIVE" \
  --after "$CANDIDATE_TREE" "$CANDIDATE_VIVE" \
  --shapes checked --blocks 1 --out /tmp/vive-builds
```

Omit `--shapes checked --blocks 1` to sample all seven shapes in ten
blocks. Each block starts with a separate empty package cache per compiler.
It builds the library, changes the body constant from 7 to 8, changes it
to 9, builds again without touching the source, then restores 7. The
library path stays fixed. The first compiler alternates across steps and
each pair of blocks starts in a randomly chosen order and its reverse.
The default seed is 17.

`clients/` retains the two generated packages for each shape.
`samples.jsonl` records the body constant and times of every pair. Wall time runs from driver launch
through process exit with the linked library on disk. CPU time sums
user and system time from `wait4`. On Linux this includes waited-for
children. Source generation, edits and calls into each library are outside
both clocks. The cold step starts with an empty package cache. The
study does not flush the operating system’s file cache.

`results.json` records the host and medians for each step and shape.
For each clock the report ranks changes by the median ratio of paired
times, largest first. A ratio above 1 means the candidate took longer. With at least six
blocks you get a conservative 95% sign-test interval. Inspect wall and
CPU time separately, then use the per-build counts of checked procedures,
planned exports and compiled objects to locate repeated work.

### Use two wheel runs

You can run [Compare Vive](../../../../.github/workflows/compare.yml)
manually in GitHub Actions. Choose two successful **Vive wheels** runs
on `main` that still have the Linux x86-64 and macOS ARM64 wheels.
The workflow runs on those native targets. It has read access to source
and build artifacts.

| Input | Value |
| --- | --- |
| `baseline_run`, `candidate_run` | Numeric IDs from the two wheel run URLs. |
| `candidate_revision` | Full commit ID shown by the candidate wheel run. |
| `draft_sources` | Enable this to time draft 491 workloads with a compatible baseline wheel. Only the baseline source checkout changes. |
| `study` | Choose `builds` for package builds, `native` for [program runtime](../../../README.md#compare-different-source-revisions), or `both`. Run `placement` to [compare function offsets](../../../README.md#compare-function-placement) or `variants` to [isolate library changes](../stdlib_variants/README.md). |
| `target` | Choose `both` for the paired study, or `linux` or `macos` to collect a missing target without repeating the other host. |

The artifact for each platform records the two wheel commits and the
source commits in `BASELINE.json` and `CANDIDATE.json`. Check these
before interpreting the results. `tools.txt` identifies the running
study revision and toolchain. The `builds/` and `native/` directories
contain separate reports. When both run, the library build timings
finish before preparation of the runtime suite.

The `placement` diagnostic runs only its fixed cases. Download the
`placement-<platform>` artifact and inspect `placement/placement.json`
and `placement/comparison.tsv`. This diagnostic skips authoring checks
and does not replace the full comparison.

For `variants`, use run `50394411538` on both sides, set `candidate_revision`
to `48c3600fa1939bf5095aa952906e435182a9d691` and disable `draft_sources`.
Only the temporary copy of the library varies. The `variants-<platform>`
artifact contains a directory per edit under `variants/`. This diagnostic
also skips authoring checks.

After ordinary timing, the study runs the [Surface authoring checks](../../../../surface/authoring/README.md#check-current-source-before-a-lock)
against the installed candidate only. The baseline need not support these
clients. Inspect `authoring/` for the JSON reports and exit codes from
`prelock`, `syntax_trial` and `recovery_trial`. A failed client fails the
job even if the other clients pass.

## Wide calls

These shapes keep the public entry small and forward `size` values
through two private generic functions. The second function also takes
one result for every update of a counter. The [wrapping and checked
forms](package_graphs.py) differ only in the addition inside that
update. A checked update can jump to a shared refusal from any call.
An edit changes the increment. The next edit restores it.

```sh
python3 benchmarks/studies/core/compiler_exports/package_graphs.py native checked 16 --edits 2
python3 benchmarks/studies/core/compiler_exports/package_graphs.py native wrapping 16 --edits 2
```

By default the study builds a library, then calls it outside the
timer at ordinary inputs and on both sides of the overflow boundary.
To study compiler cost, rerun with `--admit-only`, doubling `size`
from 32 through 256. Use `--compare-core` to alternate two builds.
If doubling the width consistently quadruples CPU time or peak
memory, inspect argument forwarding and effect summaries. If only
the checked form grows that fast, try 512 and 1,024 inputs to isolate
the cost of a shared refusal. The checker prepares the required state
of each parameter once per exit and checks it at every `?`. Repeated
searches by name here multiply the cost by the width of the frame.
SSA also has to merge many edges at that exit.
Compare the first build with the edits to see how much work
persists when the other three declarations are reused.

To isolate the cost of the frame itself, use `native inputs`. One
procedure adds each read-only word to an accumulator. The edit
changes its initial value. Both the input list and body grow with
`size`, so a scan of the body for each input shows up here even
without a call. Try 16 inputs with native execution and use
`--admit-only` for widths beyond the host's calling limits.

```sh
python3 benchmarks/studies/core/compiler_exports/package_graphs.py native inputs 16 --edits 1
python3 benchmarks/studies/core/compiler_exports/package_graphs.py native inputs 2048 --admit-only --edits 1
```

Switch from `inputs` to `values` to put the same sum in a private
worker. Its caller forwards the whole input list by value. This adds
the cost of binding a call and setting up private copies in both frames.
After an edit the caller keeps its original source.

For any `native` shape, `--core` and `--compare-core` can also
name the `vive` commands from two installed wheels. Use the same
kind of build for both. The process clock includes the time to start
the driver and the compiler.

## Host binding costs

Does a smaller C export also reduce the time to [bind host storage](../../../../core/design/packages.md#bind-stable-storage-once)? Compare a repeated binding with calls whose addresses change. A reproducible 5% slowdown in either layout warrants a closer look even if compilation is faster.

From the repository root, build each checkout with `./dev build`. The [driver](host_bindings.py) uses a C11 compiler, a C++20 compiler and `size`. It builds in temporary storage and writes JSON to stdout. Start with the two counters, then add objects and byte views. Each count pair gives writers first and readers second.

```sh
./benchmarks/bench study core-host-bindings -- --extra-objects 0 0 --views 0 0
./benchmarks/bench study core-host-bindings -- --extra-objects 20 8 --views 8 8
./benchmarks/bench study core-host-bindings -- --before-core /path/to/previous/core --seed 41 > /tmp/bindings.json
```

The [package test](../../../../core/tests/integration/packages/native_exports.py) supplies the operation. It adds one counter to another. The synthetic arguments widen the signature without adding work to the body. The default adds 20 writable and 8 read-only counters, and 8 of each kind of byte view. Counting the two original counters and the writable binding frame gives 47 regions and 30 writers. Set `--views 0 0` for a fixed-width control.

[The planner](../../../../core/Vive/Core/Native/HostABI/Ranges.lean)
counts the pairs involving at least one writer. For `N` regions and
`W` writers, there are `P = W(N − W) + W(W − 1)/2` such pairs.
Let `F` count pairs with two fixed widths. Those comparisons usually
simplify more than tests involving a runtime extent.

The wrapper uses a sorted index when `P > 16N` and
`F + 6(P − F) > 32(N + W)`. Otherwise it emits at most `64N`
flat tests. The weights estimate the cost of the two kinds of
comparison and of ordering the writers. They affect how the wrapper
checks separation. They never decide which aliases are legal.
The index uses a temporary array on the stack and finishes sorting
with an insertion pass. A reader beyond the last writer is already
disjoint. Otherwise the binary search finds the first writer that can
reach the reader, and tests whether that writer starts after it.
Include empty views and changing addresses in comparisons. If many
views are empty, short-circuiting the direct checks can be faster.

The [caller](host_bindings.cpp) checks the updated counter and all untouched cells, then confirms that aliasing the two counters refuses the binding and invalidates the previous one. After warm-up, the thread CPU clock covers argument preparation and `bind` only. `ordered` uses ascending input addresses, `repeat` reuses one permutation, and `change` cycles through 256 prepared permutations. `sparse` uses the same cycle with empty views at odd storage positions. Nonempty views span one to eight bytes. `empty` changes the object addresses while all views have length zero.

Read `binding` for median nanoseconds per call. With `--before-core`, both builds use the same seeded inputs in balanced order. `after_over` reports median paired ratios and 95% intervals. Repeat with a fresh seed and increase `--blocks` or `--calls` if parity is unresolved. `builds` reports one cold package emission and one C compilation per checkout in CPU milliseconds. Source and text bytes cover the entire exported unit, including its ordinary entry and worker. Linking and the C++ caller are excluded. Repeat the command to sample build costs. Use `--cc`, `--cxx` and `--flag` to select a toolchain and common target flags.

## Independent packages

Run the `policy diamond` example above to measure cold admission for one diamond. Size 241 measures 80 joined diamonds, each package with a private implementation for its own nominal receiver. The other families are `word` calls and `logical` imports. All three also accept `chain`. Timing starts after manifest resolution and ends after the SQLite commit. JSON reports total imported units and compiler requests, plus peak memory in bytes for the driver and the largest compiler child separately.

See the [paired package measurements](../../../results/2026-12-02-checked-composition/README.md) for timings and controls. To measure native replanning, run `python3 benchmarks/studies/core/compiler_exports/package_graphs.py native chain 96` and repeat with `fanout` in place of `chain`. In the chain, each public entry calls its predecessor and the first owns a private helper. In the fan-out, all entries call the same specialization of a private generic. The first sample builds from an empty cache. Each later sample changes the helper’s result, builds the shared library and checks every exported call outside the timer. JSON reports elapsed seconds from driver launch through publication, admission and planning times, and counts of checked bodies, regenerated recipes, rendered units and compiled objects. Use `--edits` to set the sample count and `--compare-core /path/to/before/core` to interleave two compiler builds in alternating order. Older drivers may omit the planning measurements.

### Measure type checking on shared record fields

```sh
python3 benchmarks/studies/core/compiler_exports/package_graphs.py native records 18 --edits 2
```

Each record has two fields of the preceding type. There are 19 distinct
declarations and 262,144 leaf fields. The program measures the size of
the last record without allocating one. Each edit changes a constant
in the generic size calculation. The native call checks the result.
Try depths 6, 12 and 18 and compare `check_seconds`, `cpu_seconds` and
`peak_bytes`. Doubling the field count should add only one declaration
to inspect. Use `--admit-only` to skip code generation and the native call.

### Place a procedure across a package boundary

Run `python3 benchmarks/studies/core/compiler_exports/mixed_packages.py --output /tmp/vive-mixed.json` to move a byte-reader policy between Surface and Core. The study times native calls separately from cold checking, native compilation and several incremental edits. It compares linked instruction bytes under source, body-visible and object-only dependencies. Add `--placement` to compare an ordering helper with one or two callers in all-Core, all-Surface and mixed packages. Both studies use Clang at `-O3` with ordinary object linking. See the [M5 and Xeon results](../../../results/2026-11-15-mixed-packages/README.md).

### Follow an edit through compilation and linking

Run `python3 benchmarks/studies/core/compiler_exports/packages.py --output /tmp/vive-packages.json` after building Core. The same byte library serves two clients. The study edits a private procedure, an imported reader body, a generic, a public frame and an optional callee effect. It records which proofs and native objects rerun, wall time from launch to linked output and peak RSS from `wait4`. A separately clocked native caller exercises successful reads and refusal and checks its checksum against an independent byte decoder. Whole-source, ordinary separate and ThinLTO builds use identical inputs and public signatures.

Run `./benchmarks/bench inputs ffmpeg` to fetch the pinned FFmpeg sources, then add `--motion` to `packages.py` to measure the [FFmpeg motion score](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/me_cmp/pixels.vive). The study packages the score and interpolation helpers from their original files. The edit reverses the two operands of the rounded mean in one helper. Cold builds, no-op builds, the edit and its restoration each record the package driver's wall time, maximum process RSS and rebuilt objects. Runtime is thread CPU time per 16×16 block, cycling through four interpolation phases and 64 source alignments at a 352-byte stride. A scalar pixel oracle verifies each score and the timed checksum. Use the [registered pipeline](../../ffmpeg/README.md#v360-projection-and-mpeg-4-encoding) for complete FFmpeg outputs and application clocks.

### Attribute runtime to a translation unit

To isolate a runtime gap, run `python3 benchmarks/studies/core/compiler_exports/package_boundaries.py --work /tmp/vive-call-boundaries`. It recompiles the emitted reader C with selected callers and callees in the same translation unit. A separate control keeps every boundary and passes retained inputs by value across objects. The held-out DefraDB ranker exercises two and sixteen matching candidates. Its `joined` and `local` builds place the same bodies together and change when Clang learns that workers are private to the library. The output directory contains generated C, linked disassembly and `samples.json`. Each block shuffles the runtime sampling order. Use `--seeds`, `--blocks`, `--calls` and `--decisions` to replay a run.

For a compiler change, add `--compare BEFORE_REV /path/to/before/packageCore`. This measures both compilers through the ordinary `-O3` package build without ThinLTO. A separate warm-cache clock edits the private ranker helper's equality weight and runs until the linked library is published. The witness alternates between two winning indexes and records the admitted procedure and rebuilt objects for each edit.

## Historical compiler profiles

The IDs below refer to the [original catalog](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks). To find the retained input and tools for one profile, run `./benchmarks/bench coverage core-contextual-private-calls --details`. Run the [profile driver](replay.py) with compiler trees that accept the recorded source.

These studies invoke the normal `nativeC` executable. Each row retains its checked source, root, exported symbol and any trusted foreign provider. The clock includes process startup, source loading, checking, optimization and C emission. Clang compiles emitted units outside that clock. The counter profiles an independent whole compiler process with Valgrind Callgrind's `Ir` event.

The [compiler scaling audit](../../../results/2026-11-14-compiler-scaling/README.md) measures which stages grow with declaration depth, frame width, shared dependencies and export count.

The resource-equation, label-condition and foreign-worker defaults collect every paired process clock serially, then profile independent inputs concurrently on up to four available CPUs. Issuers for a given input run in their original order. `--jobs 1` runs one profile at a time. `--full` restores the complete serial request schedule.

| Study | Historical sources | Measured request |
| --- | --- | --- |
| `core-clang-call-copies` | `1cc730a0a`, `d67d03688` | Actual UTF-8 validator or the cumulative 39-file DefraDB genesis writer. The two original exports measured compiler instructions and object bytes. |
| `core-ordinary-bindings` | `3b8caf05d`, `10305f0e9` | Two static method callers and the `f33494d43` explicit versus `6c7fa903b` ordinary WideRow sort plan. |
| `core-contextual-private-calls` | `2b90fe847`, `7d0662ad9`, `807e3f114` | Two, 32, 256 or 1,024 literal private calls in one loop, three actual WavPack exports, two DefraDB exports and the search procedure. |
| `core-label-condition-exports` | `5fd64a199`, `4bd7e8dee` | Small fixed fields and a plain loop, SHA-256, UUIDv5, MD5, or one Matroska process emitting all 23 roots. Callgrind records label hashing, target collection and render calls separately. |
| `core-resource-equation-exports` | `d59465455`, `22f14aaa7` | The original generic word, settled and refused ticket resources, a container, a DefraDB cursor and PNG unfilter. |
| `core-foreign-worker-exports` | `11e8149bb`, `7288110a8` | The original WavPack block/open and HTML conversion exports with the exact foreign-module grants. |

Run `python3 benchmarks/studies/core/compiler_exports/replay.py contextual-calls --case 'calls-*' --before-core /path/to/before/core --core /path/to/after/core`. `--full` selects every source. `--case NAME` selects one. `--check-only` emits and compiles each unit without collecting timing or instructions. Add a historical compiler with `--issuer stock=/path/to/core` or `--issuer trial=/path/to/core`. The original stock ordinary-bindings matrix uses the explicit WideRow plan. `--samples` and `--counter-repeats` control fresh clock and counter processes independently. `--artifacts DIR` preserves emitted C, objects, diagnostics and Callgrind profiles.

The service and foreign-worker manifests name Git sources for each recovered input. Files that differed from every published version are retained under `inputs/` with their original paths. The only selected-issuer spelling adjustment is the older loader's storage directive. The four scoped private-call sizes use the original two-literal repeating body. The WavPack caller snapshot uses `8cd34f00`, the registered public port source.

The historical foreign-worker experiment was a focused trial on `11e8149bb`. Apply `history/foreign-worker.patch` to that published checkout to build the original trial `7288110a8`. The label-conditions plain-loop case retains its implicit legacy frame in both selected issuers.

`core-foreign-worker-products` reuses the actual eight-root WavPack archive builder, including its value-return header, and independently emits the HTML, CID and owned foreign-buffer products. Its linked host exercises the original allocation and pipe histories. Twelve adversarial provider names exercise all 64 accepted and refused scalar calls per name in `--full`. The report records generated C/header, object/section, static archive and linked sizes and compares literal products across the original and selected issuer pairs.

`core-foreign-parameter-exports` and `core-foreign-slot-exports` reproduce the original six-root `export-local` header and the full 41-source trusted DefraDB typed-session export. `core-worker-function-exports` reproduces the original WavPack residual encoder `export-many` command. These three studies switch intact issuers behind one command path and reuse the same source files for compilers that accept the same syntax. They measure whole-process guest instructions separately from the Lake withdraw/restore clocks and protected host clients in `core-dev-loop-*`.

For the actual 23-root Matroska export, add `--case matroska --closure-census` to `core-label-condition-exports`. Its Lean reader uses the same checked root specializer as `nativeC export-many` and assigns an ID to each distinct declaration plus checked instruction array. The report counts visits, distinct concrete bodies and per-root closure sizes. Incoming facts and calling conventions remain root-sensitive.

The repeated checked analysis across the 23 Matroska roots is tracked in [issue #226](https://github.com/vive-code-lang/vive/issues/226).
