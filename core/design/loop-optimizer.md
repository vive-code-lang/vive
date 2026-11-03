# Core loop optimizer

Core plans loops on the final checked SSA graph. An ordered loop, a grouped byte operation and a tiled nest compete for the same source instructions. The C and safe Rust exporters choose from those plans using their target capabilities and the values their ABI exposes on each exit. The checked interpreter supplies the original execution. [Optimizer pipeline](../Vive/Core/Optimize/Pipeline.lean) · [Original implementation scope](https://github.com/vive-code-lang/vive/blob/794e55638a51ff818b74737e46f91f20947b2721/core/design/loop-optimizer.md)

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
        ├─ C worker variants and native target conditions
        └─ safe Rust function and result carrier
```

## From a checked graph to a schedule

| Stage | What crosses the boundary |
|---|---|
| Discovery | `Loops.discover` builds the natural loop forest from dominance and the actual success, refusal and call-preflight edges. A region contains its header, latches, entries, exits and children. Each continuation retains the original SSA edge arguments. Irreducible cycles keep their checked control flow. |
| Scalar and memory analysis | `Loops.analyze` uses header arguments to identify induction variables, strides, initial values and trip relations. `EntrySpan` combines original entry guards with extent and difference facts. A proof on every original path can remove a check in the scalar body. A caller literal or a fitted span available under a guard applies only inside that version. |
| Calls and storage | Effects identify backing objects, view windows, writes, descriptor changes and observable exits. A private checked callee can contribute bounds, table accesses or a scalar mapper. An unknown effect prevents moving work across that operation. A closed collection can supply a separate proof that a nonzero link names a live cell. |
| Candidate construction | `Loops.plan` attaches the ordered, grouped, affine and site-specific recipes to the same checked procedure. Each offer identifies the original PCs it consumes, its typed payload, supported targets, guard/setup cost, estimated work saved and generated code growth. |
| Selection | `Loops.choose` uses weighted interval selection over canonical loop ranks. An outer plan competes with the sum of its best disjoint children. The size goal prefers smaller bodies. The speed goal credits eliminated work and charges setup. A budget limits cloning. Diagnostics distinguish target, ABI availability, cost, growth and overlap. |
| Lowering | C renders the winning operations and guards for its worker and compile-target profiles. Safe Rust renders the winning operations admitted by its function ABI. Scalar tails, failed entry guards and checked refusals return to original continuations. Backedges entering an existing scalar fallback skip the speculative entry guard. |

[Loop regions](../Vive/Core/Optimize/Loops/Info.lean) · [Recurrences and spans](../Vive/Core/Optimize/Loops/Facts.lean) · [Original-path entry bounds](../Vive/Core/Optimize/Loops/EntrySpan.lean) · [Call access summaries](../Vive/Core/Optimize/Loops/AccessSummary.lean) · [Plans](../Vive/Core/Optimize/Loops/Plan.lean) · [Selection](../Vive/Core/Optimize/Loops/Select.lean) · [C worker selection](../Vive/Core/Native/WorkerSelection.lean) · [Rust preparation](../Vive/Core/Rust.lean)

## What additional loop structure buys

**Ordered execution.** A recurrence can support invariant motion or strength reduction even when the loop has an early exit. A proved trip and span can support counted iteration, bulk fills and copies. When a unit-stride loop calls a helper and only needs its range checks lifted, C can test the span on entry and keep one loop body. A short input then uses the original checks and call site. This lets the downstream compiler inline the helper on both paths. The planner derives element maps from checked operations. For example, a PCM mapper with a known zero capture can become a byte copy. When two views overlap, a forward byte loop can propagate an earlier write into a later read. The fitted ordered lowering preserves that behavior. [Motion](../Vive/Core/Optimize/Loops/Motion.lean) · [Ordered plans](../Vive/Core/Optimize/Loops/Ordered.lean) · [Element semantics](../Vive/Core/Optimize/Loops/ElementSemantics.lean)

**Grouped execution.** A checked map, first-match or reduction can process a group when all speculative reads fit and cannot observe a write from an earlier lane. A failed validation resumes at the first uncommitted scalar iteration. Earlier groups stay committed. This preserves the failure edge, live words and partially written bytes. Where the entire read span fits, C and Rust can emit a reduction without per-group preflights. Floating-point recipes also account for the observations of their native profile. [Group construction](../Vive/Core/Optimize/Loops/Lanes.lean) · [Prefix and continuation semantics](../Vive/Core/Optimize/Loops/Proof.lean) · [C lowering](../Vive/Core/Native/LoopLanes.lean) · [Safe Rust lowering](../Vive/Core/Rust/LoopLanes.lean)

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

The range-planning study separates discovery, analysis, selection, rendering and complete Core export. The native suite measures execution of generated code. Downstream Clang or rustc compilation is a third clock. The report compares the original and current compilers on identical inputs and reports handwritten C++ and Rust controls separately. [Compiler timing harness](../../benchmarks/studies/core/range_planning/README.md) · [Native suite](../../benchmarks/README.md) · [Qualification and measurements](../../benchmarks/results/2026-11-03-unified-loops/README.md)

Lean proofs cover the modeled arithmetic, dependence certificates, storage invariant, continuations and prefix recovery. Differential tests exercise the integrated planner, generated C and admitted safe Rust, including aliasing, refusal and caller-visible state. Recognizing an arbitrary source procedure as one of these modeled transformations is checked compiler code. The native renderers, runtime, external calls and downstream compilers also remain part of the trust boundary. [Core proof inventory](../Vive/Core/Proofs.lean) · [Checked optimizer integration](../tests/integration/checked_optimizer)
