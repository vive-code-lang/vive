# Working on the Core optimizer

Use this workflow to identify the checked operation, isolate the pass that changes it, replay a saved plan, and compare behavior before timing native code. An inspection can request more projections than a normal export and can therefore use substantially more memory; see the [scaling limits](../../benchmarks/results/2026-11-14-linear-compiler/README.md#evidence-limits).

Run `./dev` from the repository root, including in a linked worktree. Select another toolchain with `./dev --lake /path/to/lake`. Build messages go to stderr, leaving JSON and C on stdout.

```sh
./dev build
./dev check optimizer
./dev check bounds
./dev opt inspect ports/ffmpeg/opus/packet.vive opus_head --at 'bytes.load channels'
./dev opt compare ports/ffmpeg/opus/packet.vive opus_head --without difference-bounds --emit c
```

The Opus load reads the byte at offset nine. Its proof needs at least ten bytes.
The selected-access report gives the stronger available bound and shows the
successful window construction and size comparison that establish it. To
investigate a retained check, look at the guaranteed gap on each reachable
incoming edge. A null gap means the certified state has no lower bound for that
pair. The JSON also reports the number of tracked words and extents in the
relevant group, the total certificate count, projected edges and worklist visits.

## Select a stage or worker

| `--through` | Observation |
| --- | --- |
| `input` | Checked, specialized procedure before optimizer rewrites |
| `borrows` | SSA after borrow lowering |
| `constants` | SSA after constant propagation |
| `accesses` | SSA after access simplification and pruning |
| `calls` | Graph after call planning and context specialization |
| `bounds` | SSA and the ordinary, guarded and full worker decisions for each access |
| `loops` | The C export's loop offers, selections and reasons |
| `c` | Complete C translation unit for the export `vive_probe` |

Every offer describes the recipe considered for that worker. Its JSON `index` identifies the candidate in saved profile histories. The cost’s `width` distinguishes lane alternatives at the same site. For a selected linear byte fold or record read, the loop JSON includes `readView`, `publishes`, `exit` and `fallback`. A record also has a `shortRow` outcome. A complete exit identifies its target or the returned values. A scalar exit identifies where checked execution resumes. Inspect the two cases with `./dev opt inspect benchmarks/studies/surface/crc32/bit_steps.vive update_bits --through loops --json` and `./dev opt inspect benchmarks/studies/core/scoped_history/records/source/root_partial.vive root_partial --through loops --json`.

The default is `bounds`. Use `--json` for machine-readable graph or loop reports.
Use `--at` with a PC, source location or instruction fragment to inspect a
graph operation. Use `--proc` to select a reachable worker by symbol, unique
source name or concrete spelling such as `'copy<word>'`. The graph report lists
the source instances and symbols. C output contains the whole reachable export.

`compare` runs the same admitted input with normal settings and the requested
passes disabled, then produces a unified diff. Repeat `--without` to disable
`borrows`, `constants`, `accesses`, `contexts`, `variants`, `difference-bounds`
or `loop-lowering`. The latter selects the scalar C lowering for planned loops.
Bounds proofs and other passes can still simplify the scalar body. Use
`--emit c` when you want to see whether an analysis difference actually changes
the exported program. The normal `nativeC export` command accepts the same
pass switches. Existing module choices and explicit native trust grants can
also be supplied to inspection and C export.

## Capture, edit and replay

```sh
./dev opt repro ports/ffmpeg/opus/packet.vive opus_head --out /tmp/opus.vir
./dev opt replay /tmp/opus.vir --at 'bytes.load channels' --json
./dev opt reduce /tmp/opus.vir --at 'bytes.load channels' --keep proved --out /tmp/short.vir
./dev opt replay /tmp/short.vir --emit c --out /tmp/short.c
```

A `.vir` file is editable JSON. Each concrete worker has a typed frame, entry
and exit occupancy, and instruction blocks with explicit success and refusal
edges. The capture includes the linked declarations and module choices needed
to reconstruct the specialization on another checkout. The original source
files can be removed. A replay checks its declarations and frame layouts and
readmits graph edits. Optimizer facts and SSA identities are recomputed.

For a one-instruction edit, use `opt edit FILE.vir --proc NAME --at PC --replace
'INSTRUCTION' --out NEW.vir`. PC here indexes the saved worker's blocks.
Keep the existing edges or edit the JSON directly to change control flow.
Names beginning with `%` can denote compiler-created slots. Use the spelling in
the saved frame. Checking an edit may insert cleanup instructions and rebuild
PCs. To change a type, generic declaration, frame layout or compiler-issued
capability, edit the saved module text and use `opt refresh FILE.vir --out
NEW.vir`. Refresh regenerates all frames from those declarations.

Reduction tries removing source ranges and concrete blocks and rechecks each
candidate. If the input already contains graph edits, it preserves those edits
while shrinking blocks. For `--keep proved` or `--keep kept`, select exactly
one access. The reducer follows its source location as PCs change and preserves the required
inequality and the pass responsible for the decision. Use
`--keep mismatch -- INPUTS...` to preserve a reference/native disagreement.
For a port-specific symptom, supply `--oracle /path/to/executable`. The
reducer invokes it with the candidate snapshot path, root and remaining input
arguments. Exit 0 keeps the candidate, exit 1 discards it, and any other exit
reports the oracle failure. An oracle can use `vive opt replay PATH ROOT` on
the already built binary.

## Compare behavior and measure performance

```sh
./dev probe ports/ffmpeg/opus/packet.vive opus_head hex:4f707573486561640102380180bb0000000000 0 19
./dev probe core/tests/integration/place_values/copy_elements.vive copy_rows 10
./benchmarks/bench run opt-byte-range-sum --before . --after . --after-without difference-bounds
```

A probe compares Reference with the public C entry compiled by `CC`. Supply
decimal words, `hex:` byte pairs for a byte view, or `span:` followed by
comma-separated decimal words for a word span. The probe compares the exit,
every fresh success word result, and mutable bytes on either exit. Refusal
also checks that the native caller's output sentinels survive. Use a custom
oracle for other host ABIs or an application with external providers.

`referenceNs` measures reference execution and its entry preparation.
`coreExportNs` measures checked-program export to C. `cCompileAndLinkNs`
measures the C compiler and linker. `nativeCallNs` measures one call inside
the native process, and `nativeProcessNs` includes launch and output collection.
A single call can fall below the clock resolution. For small kernels, use the
calibrated suite for runtime comparisons. Add
`--benchmark CASE` to `./dev probe` to run a named workload with the C++ and
Rust controls. With `--without PASS`, it also builds a normal Vive arm from
the same checkout. The benchmark manifest records the disabled passes, and
the prepared artifact includes each arm's emitted C.

Use `./dev check --help` for the available focused suites. For Surface,
`./dev check surface --match process_groups` selects tests by name. The runner
installs the authoring suite’s pinned dependencies into an ignored local environment.
The benchmark
runner's selection, diagnostics and measurement policy are in
[the benchmark guide](../../benchmarks/README.md).

### Probe a Surface entry

```sh
./dev check surface --test surface.tests.component.test_shifts
./dev probe --surface surface/tests/numeric/shifts/candidate.vive keep 2 \
  --line 11 --assembly --expect '{"status":"ok","result":2}'
```

A named unittest runs in the invoking Python environment. It can select a module,
class or method. Use broad discovery for suites that require the archived research
fixtures. A Surface probe lowers the actual entry with the regular frontend, then
runs the Core probe with the same public inputs. Supply a provider with
`--core-library FILE` and select `--calls shared` to investigate helper boundaries.
The ordinary probe supports word, byte and word-span inputs. A host with callbacks
needs its application observer.

Each invocation retains the generated Core, source map, portable checked snapshot,
emitted C and JSON report in a fresh directory. Use `--out-dir DIR` to choose its
parent. The report includes the input and independent expected observation.
`firstMismatch` identifies the first observed disagreement (Reference or native).
Agreement between the executors alone cannot find incorrect Surface lowering.
With `--line N`, the mapped instructions also carry their guard decision and
operand bounds for comparisons in the selected export worker. To trace where
a bound came from, use the reported snapshot and guard PC with
`./dev opt replay SNAPSHOT --through guards --at PC`.
`surfaceExportProcessNs` includes frontend launch and loading. Core loading/admission, optimization/export,
Clang compile/link and native calls have separate clocks. Use `--benchmark CASE`
for calibrated runtime measurements. Use the reported snapshot with `opt replay`
or `opt reduce`.

`opt inspect FILE ROOT --through guards --at PC --json` reports unsigned
bounds on the two comparison operands and which incoming instructions established
them. Inspection can solve bounds on demand. `boundsAvailableInProduction`
distinguishes a certificate already used by native lowering from one computed
only to explain the site. Use `--without word-guards` to isolate native branch
folding from other consumers of the same certificate.

`--without derived-folds` disables symbolic derivation of byte recurrences
while preserving explicit table folds and other loop optimizations. The
`linearFold` offer includes its immutable table in reported growth bytes.
A caller-supplied deployment budget includes constants. The default speed
policy limits instruction expansion and lets Clang choose machine code.
