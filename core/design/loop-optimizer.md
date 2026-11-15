# Core loop optimizer

To debug a missed transformation, inspect the selected worker and target first, then compare the checked execution with the generated worker. The [optimizer workflow](../tools/optimizer.md) covers pass isolation and replay. Compiler planning time, downstream compilation and native runtime are separate measurements.

Core plans loops on the final checked SSA graph. An ordered loop, a grouped byte operation and a tiled nest compete for the same source instructions. The worker planner selects regions for each frame and optimization goal using the outputs visible on each exit. Native lowering renders the selected regions and their fallback edges. C and Rust callers enter the same workers. The checked interpreter supplies the original execution. [Optimizer pipeline](../Vive/Core/Optimize/Pipeline.lean)

```text
checked procedures after scalar, access and call specialization
        │
        ├─ discover headers, nesting and labeled SSA edges
        ├─ derive recurrences, entry spans, memory effects and call inputs
        ▼
   plans for each region and its children
        │   ordered operations · lane groups · collection probes · affine schedules
        ▼
   select compatible regions for the target, ABI and optimization goal
        ▼
   C worker variants and native target conditions
        └─ C entry or thin Rust binding
```

## From a checked graph to a schedule

| Stage | What crosses the boundary |
|---|---|
| Discovery | `Loops.discover` builds the natural loop forest from dominance and the actual success, refusal and call-preflight edges. A region contains its header, latches, entries, exits and children. Each continuation retains the original SSA edge arguments. Irreducible cycles keep their checked control flow. |
| Scalar and memory analysis | `Loops.analyze` uses header arguments to identify induction variables, strides, initial values and trip relations. `EntrySpan` combines original entry guards with extent and difference facts. A proof on every original path can remove a check in the scalar body. A caller literal or a fitted span available under a guard applies only inside that version. |
| Calls and storage | Effects identify backing objects, view windows, writes, descriptor changes and observable exits. A private checked callee can contribute bounds, table accesses or a scalar mapper. An unknown effect prevents moving work across that operation. A closed collection can supply a separate proof that a nonzero link names a live cell. |
| Candidate construction | `Loops.plan` attaches the ordered, grouped, affine and site-specific recipes to the same checked procedure. Each offer identifies the original PCs it consumes, its typed payload, supported targets, guard/setup cost, estimated work saved and generated code growth. |
| Selection | `Loops.choose` uses weighted interval selection over canonical loop ranks. An outer plan competes with the sum of its best disjoint children. The size goal prefers smaller bodies. The speed goal credits eliminated work and charges setup. A budget limits cloning. Diagnostics distinguish target, ABI availability, cost, growth and overlap. |
| Lowering | C emission and inspection consume the same winning recipe, including its selected lane width, certified operations and continuations. Rust bindings use these native selections. Scalar tails, failed entry guards and checked refusals return to original continuations. Backedges entering an existing scalar fallback skip the speculative entry guard. |

[Loop regions](../Vive/Core/Optimize/Loops/Info.lean) · [Recurrences and spans](../Vive/Core/Optimize/Loops/Facts.lean) · [Original-path entry bounds](../Vive/Core/Optimize/Loops/EntrySpan.lean) · [Call access summaries](../Vive/Core/Optimize/Loops/AccessSummary.lean) · [Typed recipes](../Vive/Core/Optimize/Loops/Implementation.lean) · [Plans](../Vive/Core/Optimize/Loops/Plan.lean) · [Selection](../Vive/Core/Optimize/Loops/Select.lean) · [Worker planning](../Vive/Core/Optimize/Workers.lean)

## Which schedules share an implementation

The 21 names in loop reports identify choices the cost model can price independently. Several use the same analysis and lowering.

| Profile names | Shared work and reason for the alternatives |
|---|---|
| `structured`, `short`, `counted` | Discover the successful path from the header to its returning jump once. All three copy that path with the same C emitter and keep the original failure edges. A structured loop retests its counter after calls. Peeling and fitted accesses additionally prove a unit advance and a stable limit. Only fitted accesses may omit the checks covered by their entry guard. |
| `ordered`, `span` | Both use an ordered trip and its checked access spans. The shared-body variant tests the spans on entry and sets a flag used by the original accesses. The copied variant can also move invariant work or replace a whole transfer. |
| `predicate`, `byteRun`, `equalFields` | All skip a matching prefix. The first two share the bounded byte-load and comparison decoder. A predicate can have several rejection edges. A masked scan enters at the accepting latch and preserves whether the cursor advanced before a mismatch. Paired-field equality reads a second view and may dispatch directly on byte order. |
| `copy`, `move`, `repeatStore` | Bulk memory operations share candidate discovery. A bounded copy can commit a partial prefix and has two ordered exits. A same-view move needs direction and overlap proofs. A repeated store must prove the element fits its layout. Each retains its own completion code. |
| `lanes`, `channels`, `finiteFma` | Lanes and channels share the typed scalar expression body. Lane grouping needs dependence and replay checks. Channels prove independence across channels while carrying state between samples. Finite FMA relies on a guarded caller and a specialized worker. |
| `version`, `strip`, `affine` | Versioning clones a region with stronger bounds facts. A strip fits an inclusive strided read loop. An affine schedule can reorder a nest and must prove that the new order respects dependencies. |
| `counterCycle`, `countShifts`, `linearFold`, `record` | Each replaces repeated work with a summary. Their proofs cover a common counter exit, a closed-form shift count, a linear byte transition, and the words observable on record validation and refusal, respectively. |

[Checked laps](../Vive/Core/Optimize/Loops/Lap.lean) · [Ordered schedules](../Vive/Core/Optimize/Loops/Ordered.lean) · [Byte-scan recognition](../Vive/Core/Optimize/ByteScan.lean) · [Lowering recipes](../Vive/Core/Optimize/Loops/Implementation.lean)

## What additional loop structure buys

The planner uses checked trip counts, extents, effects and output demand to choose bulk transfers, grouped maps or affine schedules. A guarded transformation must preserve the original refusal and publication order; failed guards or speculative validation resume the checked scalar continuation. Floating-point groups additionally preserve admitted control state and status behavior.

For the detailed transfer, map, collection and affine cases, see the [dated implementation walkthrough](https://github.com/vive-code-lang/vive/blob/55943b26ed1de6a2b16035995934688ecf4091a6/core/design/loop-optimizer.md#what-additional-loop-structure-buys). The current recipe table above and inspection output describe the selected implementation.

## Inspect, test and measure

From `core/`, these commands show the checked procedure and the schedules its normal export selects.

```sh
lake exe vive ssa ../benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive pcm_16_ll
lake exe vive loops ../benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive pcm_packet --proc pcm_16_ll --target c --goal speed --json
```

The root determines call specializations. `--proc` selects a reachable source procedure or specialization. A report includes actual selected and rejected candidates, coverage, entry guards and reasons. Detailed affine assessments are computed on demand. Use `make test-core-loops` from the repository root for the focused suite. [Command reference](../bench/optimizer/README.md) · [Test targets](../../Makefile)

The range-planning study separates discovery, analysis, selection, rendering and complete Core export. The native suite measures execution of generated code. Downstream Clang or rustc compilation is a third clock. The report compares the original and current compilers on identical inputs and reports handwritten C++ and Rust controls separately. [Compiler timing harness](../../benchmarks/studies/core/range_planning/README.md) · [Native suite](../../benchmarks/README.md) · [Loop unification measurements](../../benchmarks/results/2026-11-03-unified-loops/README.md) · [Typed maps and bulk-transfer measurements](../../benchmarks/results/2026-11-03-typed-loop-bodies/README.md)

Lean proofs cover the modeled arithmetic, dependence certificates, storage invariant, continuations and prefix recovery. Differential tests exercise the integrated planner, native workers through C and Rust callers, including aliasing, refusal and caller-visible state. Recognizing an arbitrary source procedure as one of these modeled transformations is checked compiler code. The native emitter, runtime, external calls and downstream compilers also remain part of the trust boundary. [Core proof inventory](../Vive/Core/Proofs.lean) · [Checked optimizer integration](../tests/integration/checked_optimizer)
