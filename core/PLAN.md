# Core execution plan

Jeff's team owns the checker, optimizer, native backend and runtime. Coordinate changes to lowering, library contracts or the host interface through the [joint plan](../docs/surface-core-plan.md). The [Core specification](spec/SPEC.md) defines supported behavior. The [design guide](DESIGN.md) traces it through the implementation.

## Release priority

Use the [joint release sequence](../docs/surface-core-plan.md#release-sequence-and-developer-requests)
to qualify the current CPU profiles and unchanged 1.x clients before
expanding the target matrix. For the [package edit trial](../docs/surface-core-plan.md#first-joint-deliverable),
supply checked per-exit changes and proof dependencies, not a second parser.
Qualify Linux ARM64 on hardware before advertising deployment support.
Keep event providers, solvers and executors optional. Compare retained
dependencies on a leaf export and a matched application before adoption.

## Immediate priorities

For the [joint evidence trial](../docs/surface-core-plan.md#independent-source-and-exit-evidence),
start with a storage call that can refuse after a write. Compare an eager
update with a staged one. Report the entry place, visible prefix, outstanding
custody and untouched region at each exit. For a returned loan, check its
final value at loan end, not just at return. Check short writes and retry
against provider replies; neither permission nor a successful write proves
durability. Repeat at cancellation checkpoints, distinguishing request from
quiescence and post-join observation.

- **Which property is missing for a particular entry?** Request its [proof coverage](design/checked-declarations.md#check-proof-coverage). Name the unsupported instruction or provider assumption before extending a proof. The [formal inventory](../benchmarks/results/2026-12-02-formal/README.md) shows how to interpret claims across standalone, package and provider-backed entries. Check emitted code separately on the target host.
- **Which stage makes a build slow?** Use the [package study](../benchmarks/results/2026-12-02-checked-composition/README.md) for fresh, unchanged and edited builds, or the [export study](../benchmarks/studies/core/compiler_exports/README.md) for specialization and C emission. Isolate the stage on a representative graph. Measure the full build and peak memory to see whether a local change helps developers.
- **Why does a leaf export pull in a runtime helper?** Trace the export's calls, providers and disposers through the [package build](design/packages.md) to the linker map. Identify the dependency that retains the unexpected symbol. Count required libraries and data files with the executable.
- **Does an owning operation clean up on every exit?** Start with the [resource rules](std/resource.md) and [recursive disposal fixture](bench/owned-vector/recursive.vive). For a new layout or host boundary, force an allocation denial or provider refusal. Check the original owner's address, the release order and the caller state on each exit.

<a id="transformation-obligations-before-representation-wins"></a>

## Validate existing motion before expanding it

Moving a division to the loop header can introduce a refusal on a zero-trip path. Moving an allocation ahead of a write can hide that write if the allocation fails. Check both the value at the original use and what the caller could observe before that use. The [motion replay](../docs/research/math-corpus-coverage/experiments.md#validate-the-selected-core-motion-plan) compares selected guarded and peeled loops with Reference. It includes a bypassed divide and a missing or doubled recurrence update.

The [fixture classifier](tests/integration/loop_plans/ValidateMotion.lean) asks a narrower question: on every modeled path from a proposed placement, must the original divide be reached with the same operand definitions? A shared suffix is not a cycle. A call whose two continuations reach the divide need not return at all. Even on a positive acyclic diamond, moving the divide might change which writes precede a refusal. Do not promote an anticipation result into placement permission. Before widening this experiment, identify a real selected worker that needs a moved fallible operation and specify the observable prefix that would have to agree.

<a id="one-small-translation-evidence-pilot"></a>

## Prove a lowering at its call site

The [signed predicate pilot](../docs/research/math-corpus-coverage/experiments.md#prove-the-generated-shared-signed-reference-frame) proved successful shared value and branch calls on its pinned Reference frames, including the restored argument slots on both branch exits. This does not certify a new compiler revision. For another lowering, identify the exact claim in the [coverage report](design/checked-declarations.md#check-proof-coverage) first. If it leaves a gap, use the checked export and an independent source expectation. A useful control returns the correct Boolean while corrupting a caller slot. Record which observations the theorem relates and which rely on the renderer, C compiler or foreign provider.

<a id="retained-failure-scope-coordination"></a>

## Value use and call transport

Use the [transport plan](design/value-transport-plan.md) when a call site needs a different representation. A Core `val` parameter takes a copy. An ordinary formal can write back to its caller on either exit. Surface can pass a scalar snapshot that the Core callee may mutate or consume. Start from the actual argument binding and its permitted reads, writes and transfers. A caller that relies on a fact inferred from a private body needs a dependency on that body or a published promise checked at its definition. Surface owns [failure-scope qualification](../surface/PLAN.md).

For a candidate such as returning a word with a status, identify a concrete call across an object boundary. Compare the existing worker and `--value-root` wrapper with the candidate under the same target ABI, with and without LTO. Check ordinary refusal, fault, caller write-back and the value left in the output slot on each exit. Include adapters and dispatch in the time and size measurements. A public change goes through [paired specification review](../docs/spec/README.md).

## Cache and evidence publication

For a cache change, compare a warm build after a private edit with a fresh build of the edited source. The [scoped-import checks](tests/integration/packages/scoped_imports.py) exercise changed implementations behind stable declarations. Follow each consumed fact into the affected package or object. For publication changes, exercise concurrent writers and an interrupted write, then read the published artifact through its normal consumer. Record the source revision, tools, target and flags with the [producing receipt](../docs/artifacts/README.md).

<a id="runtime-and-deployment-trials-after-the-contracts"></a>

## Decision gates

The [qualification sequence](design/value-transport-plan.md#qualification-sequence) runs from counterexamples through matched applications. For a scheduler change, compare sequential and scoped worker execution on balanced, skewed and refusal-heavy inputs. Observe dispatch failure, fallback and join order. For a deployment change, match features and report installed bytes, startup, RSS and throughput. The [DefraDB oracle](https://github.com/vive-code-lang/vive/issues/25) governs application parity. For authoring efficiency, the [held-out protocol](../surface/authoring/acceptance/REGISTRATION.md) requires Surface/Core ratios of at most 0.50 for source tokens, provider tokens across matched successes and provider tokens per accepted task including failed attempts.

When work lands, update the guide that describes the behavior, link the dated result and replace the completed question here with the remaining decision. Follow the [documentation standard](../docs/documentation.md) and [coordination workflow](../docs/agent-coordination.md).

<a id="independent-direction-review-bounded-follow-ups"></a>

The [earlier plan](https://github.com/vive-code-lang/vive/blob/74aa0006e915daf1444e7fdb6eeda1efe98b44f5/core/PLAN.md) records the Bend and Fable reviews, the candidate ABI and sharing experiments, and the original acceptance criteria.
