# Core loop optimizer

Core plans loops on the final checked SSA graph. An ordered loop, a grouped byte operation and a tiled nest compete for the same source instructions. The worker planner selects regions for each frame and optimization goal using the outputs visible on each exit. Native lowering renders the selected regions and their fallback edges. C and Rust callers enter the same workers. The checked interpreter supplies the original execution. [Optimizer pipeline](../Vive/Core/Optimize/Pipeline.lean) · [Original implementation scope](https://github.com/vive-code-lang/vive/blob/794e55638a51ff818b74737e46f91f20947b2721/core/design/loop-optimizer.md)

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

**Ordered execution.** A recurrence can support invariant motion or strength reduction even when the loop has an early exit. A proved trip and span can support counted iteration, bulk fills and copies. When a unit-stride loop calls a helper and only needs its range checks lifted, C can test the span on entry and keep one loop body. A short input then uses the original checks and call site. This lets the downstream compiler inline the helper on both paths. The planner derives element maps from checked operations. For example, a PCM mapper with a known zero capture can become a byte copy. When two views overlap, a forward byte loop can propagate an earlier write into a later read. The fitted ordered lowering preserves that behavior. [Motion](../Vive/Core/Optimize/Loops/Motion.lean) · [Ordered plans](../Vive/Core/Optimize/Loops/Ordered.lean) · [Element semantics](../Vive/Core/Optimize/Loops/ElementSemantics.lean)

Word and byte streams use the extent unit of their descriptor. When the first index is affine in the loop limit, the planner combines monotone streams on the same view into one capacity test. It compares the limit against the available extent by division, so computing the guard cannot wrap. The fitted copy retains the original indices, branches, and exits. A short view runs the checked body, which can still exit successfully before it reaches a missing field.

**Bulk buffer initialization.** A contiguous byte load followed by a checked append can copy the fitted span and advance the buffer length once. The entry tests cover the source range and remaining capacity. A separate backing can follow from fresh allocation or from a runtime range test. If capacity runs out, the original loop publishes each byte up to the first refusal. The plan reconstructs induction variables at the exit or leaves a final scalar iteration to produce other live results. [Transfer recognition](../Vive/Core/Optimize/Loops/Bulk.lean) · [Reference buffer laws](../Vive/Core/Optimize/Loops/BulkProof.lean)

**Grouped execution.** A bounded walk through checked helper calls builds one expression graph for a lap. Caller constants can resolve a branch and its joined value. A sampled access records its row origin, cursor, stride, divisor and byte layout. For example, an inner pixel loop can read one chroma byte for two pixels and write a four-byte pixel on each iteration. Fitted spans preserve source order, and independent stores can use a vector loop after the planner or an entry guard establishes separation. A failed validation resumes at the first uncommitted iteration with its source-visible frame and written prefix. [Helper composition](../Vive/Core/Optimize/Loops/Lanes/Helpers.lean) · [Access projection](../Vive/Core/Optimize/Loops/Lanes/Access.lean) · [Prefix and continuation semantics](../Vive/Core/Optimize/Loops/Proof.lean)

**Floating-point maps.** The lane graph retains floating-point operations that can affect status flags even when the result is dropped. A grouped body must prove that each such operation uses independent lane inputs and that an earlier refusal cannot skip it. C lowers supported binary32 groups to packed arithmetic under the admitted IEEE control state. Exceptional groups restore the saved status and resume in the original loop, preserving scalar library behavior. Other fitted expressions have an ordered C lowering. Rust callers use the same grouped workers. [Typed expressions](../Vive/Core/Optimize/Loops/Lanes/Expression.lean) · [Packed C lowering](../Vive/Core/Native/PackedLanes.lean)

**Numeric width and guards.** When a loop needs a word returned by a helper with constant inputs, the checked evaluator computes the successful outputs together within a shared instruction budget. This can recover fixed-point coefficients before the pixel loop. A lane value carries an unsigned upper bound and a bound on the magnitude of its representative modulo $2^{64}$. Those facts justify a 32-bit multiply or arithmetic shift and reconstruct the full word at its next observation. For floating-point maps, a final nonfinite result check can cover earlier operations when the checked arithmetic guarantees propagation to that result. Operations with independent library range or domain behavior retain their own replay tests. [Word-range proofs](../Vive/Core/Optimize/Loops/Lanes/WidthProof.lean) · [Nonfinite propagation](../Vive/Core/Optimize/Loops/Lanes/FrontierProof.lean)

**Data-dependent traversal.** A sparse hash probe follows its links in source order. A geometry guard establishes the directory and next-link extents. Eliminating the occupied-cell check additionally requires proof that constructors and mutations conserve the multiset of live links, including their refusal paths. Unknown producers, exposed representations and unrecognized mutations keep the original cell check. [Storage planning](../Vive/Core/Optimize/Loops/Storage.lean) · [Invariant](../Vive/Core/Optimize/Loops/Storage/Invariant.lean) · [Reference updates](../Vive/Core/Optimize/Loops/Storage/Updates.lean)

**Affine nests.** Project iteration coordinates, checked access widths, constant or guarded pitches, constant floor division and monotone inner limits. Try strip-mining, interchange, tiling or adjacent fusion. For each pair of potentially conflicting accesses, the solver must rule out a reversed dependence, using integer divisibility and bounded Fourier–Motzkin elimination. The generated preheader checks extent and separation assumptions before reordering. A missed guard runs the original nest, preserving which stores precede a possible refusal. [Projection](../Vive/Core/Optimize/Loops/Affine/Projection.lean) · [Dependence certificates](../Vive/Core/Optimize/Loops/Affine/Constraints.lean) · [Schedule legality](../Vive/Core/Optimize/Loops/Affine/Schedule.lean)

The scheduler chooses the order of up to two axes in a higher-rank nest and executes residual axes in original order. This supports the three-axis JPEG IDCT while preserving its inner reduction. Its horizontal and vertical passes must remain separate because a vertical row reads horizontal rows that a fused execution would still be computing. A pointwise pair with independent rows can fuse. Unknown effects, an unbounded inner footprint or an inconclusive dependence proof leave the original order available. [Rank, triangular and IDCT witnesses](../tests/integration/loop_affine/rank.py) · [Sibling fusion and Rust execution](../tests/integration/loop_affine/check.py)

## Inspect, test and measure

From `core/`, these commands show the checked procedure and the schedules its normal export selects.

```sh
lake exe vive ssa ../benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive pcm_16_ll
lake exe vive loops ../benchmarks/cases/ports/ffmpeg/audio/audio_pcm_maps/packet.vive pcm_packet --proc pcm_16_ll --target c --goal speed --json
```

The root determines call specializations. `--proc` selects a reachable source procedure or specialization. A report includes actual selected and rejected candidates, coverage, entry guards and reasons. Detailed affine assessments are computed on demand. Use `make test-core-loops` from the repository root for the focused suite. [Command reference](../bench/optimizer/README.md) · [Test targets](../../Makefile)

The range-planning study separates discovery, analysis, selection, rendering and complete Core export. The native suite measures execution of generated code. Downstream Clang or rustc compilation is a third clock. The report compares the original and current compilers on identical inputs and reports handwritten C++ and Rust controls separately. [Compiler timing harness](../../benchmarks/studies/core/range_planning/README.md) · [Native suite](../../benchmarks/README.md) · [Loop unification measurements](../../benchmarks/results/2026-11-03-unified-loops/README.md) · [Typed maps and bulk-transfer measurements](../../benchmarks/results/2026-11-03-typed-loop-bodies/README.md)

Lean proofs cover the modeled arithmetic, dependence certificates, storage invariant, continuations and prefix recovery. Differential tests exercise the integrated planner, native workers through C and Rust callers, including aliasing, refusal and caller-visible state. Recognizing an arbitrary source procedure as one of these modeled transformations is checked compiler code. The native emitter, runtime, external calls and downstream compilers also remain part of the trust boundary. [Core proof inventory](../Vive/Core/Proofs.lean) · [Checked optimizer integration](../tests/integration/checked_optimizer)
