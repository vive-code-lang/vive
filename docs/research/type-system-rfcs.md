# Vive type system RFCs

All 14 proposals were accepted on December 2, 2026. The original questions and examples below refer to [the earlier compiler](https://github.com/vive-code-lang/vive/tree/21fa1f949f). The linked guides describe the current rules.

## What shipped

| RFC | What a programmer can do | Evidence and limits |
| --- | --- | --- |
| 01 | Extract a helper without losing a vacancy it leaves intact. | [Per-exit frame analysis](../../core/Vive/Core/CallFrame.lean) and [a retry after refusal](../../core/tests/integration/typed_modules/frame.vive) |
| 02 | Decode a request once and borrow its validated fields. | [KV requests](../../examples/durable-kv/wire/wire.vive) retain the original packet. |
| 03 | Hand a worker permission to fill one slot exactly once, or return it vacant. | [Task groups and destinations](../../core/std/sync.md#reserve-a-result-slot) |
| 04 | Require a sync receipt to acknowledge a revision. | [KV journal](../../examples/durable-kv/journal/journal.vive). The [receipt proof](../../core/Vive/Examples/DurableKV/Journal.lean) follows partial writes and sync on the same file. The provider and filesystem determine persistence. |
| 05 | Share a record when its reachable fields are safe to read concurrently. | [Worker admission](../../core/spec/SPEC.md#vc-008). Transfer and sharing are separate. |
| 06 | Permit only named effects on a particular input or field. | [Resource policies](../../core/std/sync.md#resource-scoped-calls) follow selected callbacks and sealed imports. |
| 07 | Opt into checking for cycles in lock, join and channel waits. | [Interaction model and instruction replay](../../core/std/sync.md#check-for-deadlock). Unknown waits prevent certification. This requires valid, distinct handles and declared provider behavior. |
| 08 | Reuse a returned index bound for the same view on the same exit. | [Package summaries](../../core/design/packages.md#what-a-library-publishes) are optional for optimization. |
| 09 | Keep public guarantees stable as generic bodies and dependencies change. | [Export promises](../../core/design/packages.md#pin-a-public-promise) apply in the compiler and editor. |
| 10 | Inspect a missing expression and test fills without writing or executing a draft. | [Typed holes](../../editors/vive/README.md#typed-holes). Unresolved holes cannot compile. |
| 11 | Reconstruct the types, loan states and requirements of a resolved Core graph. | [Exact decisions](../../core/design/explicit-typing.md) cover explicit and inferred judgments at the selected preservation plan. Lexical resolution is a premise. |
| 12 | Account for live, pending and released owners and exclusive byte writes during nested joins. | [Per-entry proofs](../../core/design/checked-declarations.md#check-proof-coverage) report supported instructions and assumptions. |
| 13 | Check each selected body and the whole mixed program. | [Composed proofs](../../core/Vive/Compiler/Correspondence/Safety.lean) transport Reference guarantees to expanded source. Providers must meet the reported obligations. |
| 14 | Validate a bounds-check removal against the final memory access. | [Validation and fallback](../../core/design/loop-optimizer.md#when-a-check-can-disappear). Lean relates ordinary and guarded removals to the actual addresses and extents. Rendering, native execution and other optimizations remain trusted. |

All 33 durable KV procedures and ten Benchmarks Game entry points have typing, linking and whole-program certificates. Ownership is proved without provider replies for 18 of these entries. The other 25 depend on explicit provider contracts.

The [formal qualification report](../../benchmarks/results/2026-12-02-formal/README.md) includes the repository sweep, exclusions, compiler cost and native comparisons. The [original evaluation](../../benchmarks/results/2026-12-02-typed-programs/README.md) records the first 12 execution proofs. To see the evidence for one program, run `./dev coverage examples/durable-kv/service service.main`.

## Original proposals

### RFC 01 — Preserve facts across calls

Calling an empty helper can make Core [forget a slot is vacant](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/Vive/Core/VacantSuffix.lean#L25-L33). Infer what each callee can change, including through aliases and captures. The [frame rule](https://www.cs.ox.ac.uk/people/hongseok.yang/paper/popl09.pdf) would preserve unrelated facts for both checker and optimizer. Extracting a helper would need no extra annotations.

### RFC 02 — Carry validation in borrowed values

Return `Put` with a sealed `Utf8Key` and a value slice. Swapping two lengths in a copy of the [journal](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/examples/durable-kv/journal/journal.vive#L95) changed `fruit → pear` to `frui → tpear`. Track borrows inside variants so callers can reuse validation without copying. They must finish reading before refilling the buffer. [EverParse](https://www.usenix.org/conference/usenixsecurity19/presentation/delignat-lavaud)

### RFC 03 — Reserve a destination once

Give each claimed job a [single-use destination](https://arxiv.org/abs/2503.07489) for its result. Workers must fill or return it before the storage can move. The checker tracks which queue and slot it belongs to. That rules out duplicate and wrong-queue writes and removes the [publication retry](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/std/tasks.vive#L39-L63).

### RFC 04 — Require evidence before acknowledging a write

Deleting the [journal sync](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/examples/durable-kv/journal/journal.vive#L95-L102) still type-checks. Only a successful write and sync may issue a receipt tied to that store and revision. Authors must pass this receipt to acknowledge the write. Tracking its identity catches skipped syncs and stale receipts. The storage provider remains trusted. [SquirrelFS](https://www.usenix.org/conference/osdi24/presentation/leblanc)

### RFC 05 — Derive safe sharing separately from transfer

Replace the [scalar-only sharing rule](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/Vive/Core/Requirements/Predicate.lean#L30-L45) with a check of reachable fields. Two workers could then borrow a plain record without copying. Opaque providers must justify sharing hidden state. Ordinary records need no annotation. [Rust `Sync`](https://doc.rust-lang.org/std/marker/trait.Sync.html)

### RFC 06 — Restrict effects by resource

Let the [store guard](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/examples/durable-kv/service/server.vive#L25-L55) permit journal sync while excluding socket waits and reacquisition of that lock. Infer effects through callbacks. Library authors specify the policy once, so callers need fewer manual guards. Keep `isolated` as the simple default for locked callbacks. [Classifying capabilities](https://doi.org/10.1145/3839474)

### RFC 07 — Make deadlock freedom opt-in

Track lock identities, joins and [channel protocols](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/bench/concurrency/network-effects/README.md) to rule out circular waits. Certification requires known waits on every path, including cancellation. Reserve that analysis and any required restructuring for APIs promising deadlock freedom. It cannot guarantee termination. [Priority Sesh](https://arxiv.org/abs/2103.14481)

### RFC 08 — Keep simple facts about values

Let a helper promise that its returned index is in bounds for a particular view. Track simple relations until the index or extent changes. One check can then serve many reads. Harder cases keep runtime checks, so callers need no proof annotations. [Flux](https://arxiv.org/abs/2207.04034)

### RFC 09 — Make package guarantees stable

Check generic bodies against public requirements, effects, loan origins and obligations on each exit. Maintainers commit to those promises at exports. Extending [dependency tracking](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/design/packages.md#what-the-compiler-reuses) to these promises lets teams change implementations independently. Keep optional optimization facts separate from typing. [Backpack](https://people.mpi-sws.org/~dreyer/papers/backpack/paper.pdf)

### RFC 10 — Check unfinished branches in the editor

Extend [call inspection](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/design/checked-declarations.md#inspect-a-call) to show a missing expression’s expected type, live owners, permitted calls and duties on each exit. Partial checking costs tooling work but helps authors and agents repair one branch without reconstructing its callers. Builds still require complete code. [Hazel](https://arxiv.org/abs/2409.00921)

### RFC 11 — Prove the Core checker matches its rules

Write typing rules for fully annotated Core independently of the checker. Prove the checker terminates and accepts exactly what those rules permit. Maintaining both descriptions costs proof work but exposes accidental rejections and unsound acceptances. Authors gain predictable rules without writing proofs. [Existing session example](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/Vive/Protocol.lean#L58-L103)

### RFC 12 — Prove ownership throughout parallel execution

Prove that every Core step preserves ownership and valid borrows under interleaving. The hard part is extending [worker return proofs](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/Vive/Core/Reference/ParallelReturn.lean#L125-L161) from slots to shared memory. One reusable proof should cover [all five outcomes](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/std/tests/sync/results.vive#L15-L38) and survive an unused local, which currently defeats [scheduler certification](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/Vive/Frame/WordGraph.lean#L79-L84). No new syntax.

### RFC 13 — Prove Surface and linking preserve meaning

Prove that lowering and linking preserve evaluation order, arithmetic, ownership and method selection. This lets Surface reuse Core’s safety proofs. Authors may need to pin ambiguous choices at public boundaries. That makes moving a helper between modules predictable. [Bidirectional typing](https://arxiv.org/abs/1306.6032)

### RFC 14 — Validate risky optimizations

Extend [existing bounds proofs](https://github.com/vive-code-lang/vive/blob/21fa1f949f5dcacf70e521fe2d931e8194b7b5c6/core/Vive/Core/Optimize/Pipeline.lean#L108-L125) to validate each removal against the transformed code. Keep the check if validation fails. A small verifier adds compile time but catches optimizer mistakes without burdening authors. Native rendering and Clang remain trusted. [Cogent](https://doi.org/10.1017/S095679682100023X)
