# Passing values between Core workers

Before changing a worker signature, identify what each caller can observe when the call returns. A caller might need the original address of a field, the word it held when the call began, or the new word written by the callee. The same C type can serve all three uses. The checked procedure determines which one the worker must implement. [Core specification](../spec/SPEC.md) · [Surface specification](../../surface/spec/SPEC.md)

This guide traces an implemented call and sets out the experiments for changing how calls pass arguments or publish results. The S1–S7 plan comes from the [joint research review](../../docs/research/value-use-and-call-transport.md). Its [independent controls](../../docs/research/object-model-controls.md) record the revisions, toolchains and limits of the original experiments.

## Start from the implemented compiler

A helper that reads a record through `&T` can often use the caller's
field directly. In [`shared`](../tests/integration/checked_optimizer/snapshots.vive),
`measure(position, 7)` reads a field of an immutable input. The
optimizer redirects the private loan to that field. The checked graph
keeps the read, and the native compiler can discard the unused copy.
In `adjacent`, the caller edits its tracks after `distance` returns.
The two copies and their loans fill fresh local slots in one basic block.
Each loan reaches only `distance`, which takes shared references and
scalars and reads a pair of indexed points. Both loans can address
the two paths directly. In `delegated`, the summary for `shifted`
maps both paths to their indexed reads in `distance`.
In `fields` the reader addresses only scalar
members, so the native compiler can replace the local copy with the
specific scalars it needs. An intervening write, a join, or a
second observer ends this reasoning for a mutable source. The remaining
callers keep their copies across a sibling edit, a returned reference
or a foreign address comparison. [Source fixture](../tests/integration/checked_optimizer/snapshots.vive)
Write `&position` when you intend to lend the original field.

A private fixed array can occupy the first field of its construction prefix.
Opening or closing it then changes which slot owns the cells. A short prefix
still refuses to close. Both places must have definite occupancy and be
separate from other field assignments. The compiler checks every operand,
including a call output the callee might write before refusing.
[Placement and transfer proofs](../Vive/Core/Native/Transfers/Prefix.lean)
use the checked slot states and the host's address for the first field.
[Fault and cleanup example](../bench/slice-edit/exception.vive)

In `borrowed_copy`, the caller reads a big-endian word into `raw`, copies it into `copy`, borrows `copy`, then overwrites `raw`. The helper reads through the borrow. With 42 in the input and 3 as the replacement, the result must be `3 ^ 42 = 41`. A rewrite that treats the two slots as interchangeable after the assignment would compute `3 ^ 3 = 0`. [Source fixture](../tests/integration/checked_optimizer/accesses.vive) · [Independent expected results](../tests/integration/fixed_byte_reads.py)

From the repository root with the [Core toolchain](../README.md#try-it), inspect the borrow, follow it into C, and check the result.

```sh
fixture=core/tests/integration/checked_optimizer/accesses.vive
./dev opt inspect "$fixture" borrowed_copy --through borrows
./dev opt inspect "$fixture" borrowed_copy --through c
./dev probe "$fixture" borrowed_copy hex:000000000000002a 0 3 --expect '{"status":"ok","result":41}'
```

The graph shows `borrow &copy` followed by `bind raw = %mode`. In C, follow the address assigned to the loan into the helper and find the dereference. The probe checks the reference and native results against the supplied expectation. In the same fixture, `borrowed_join` selects a different place on each branch, and `borrowed_result` returns a loan into one of two fields. Use these cases when a proposed optimization relies on knowing the address across a join or return. [Optimizer workflow](../tools/optimizer.md)

| Question | Where to inspect |
| --- | --- |
| Can a caller supply a literal, repeated word or projected field? | [Scalar input checking](../Vive/Core/ScalarInputs.lean) applies the read-only requirement at the call. [Preservation analysis](../Vive/Core/ScalarInputs/Forwarding.lean) follows writes and forwarded arguments in the checked graph. |
| Which value is visible through a shared reference? | [Borrow lowering](../Vive/Core/Optimize/Borrows.lean) follows the contents at the use and the place from which a returned loan originates. |
| What does the C worker receive? | The [argument plan](../Vive/Core/Native/Arguments.lean) selects an address, a value, a distinct scalar temporary or a view descriptor. Compare the [emitted argument](../Vive/Core/Native/CallOperands.lean) with the formal in the [worker prototype](../Vive/Core/Native/WorkerPrototype.lean). |
| How does that plan relate to the checked call? | [Transfer certificates](../Vive/Core/Native/Transfers/Check.lean) relate the selected operands to the modeled entry, refusal, return and caller slots under the stated premises. C execution and downstream compilation remain trusted. |
| Can a producer write an owner descriptor directly into a fresh record field? | A [single suffix check](../Vive/Core/Optimize/RecordFields/Transfer.lean) follows jumps and record packs to the selected return. Its [execution proof](../Vive/Core/Optimize/OutputCommitProof.lean) preserves memory in that suffix. [Record forwarding](../Vive/Core/Optimize/RecordFields.lean) also [tracks the field and its root on both exits](../Vive/Core/Optimize/RecordFieldsProof.lean). The [producer](../Vive/Core/Optimize/OutputCommit.lean) must leave the destination untouched on refusal, including through recursive calls. Otherwise the worker uses a temporary. |
| What does the host see? | [Wrapper selection](../Vive/Core/Native.lean) chooses the callable entry. [Host ABI lowering](../Vive/Core/Native/HostABI.lean) checks host ranges and publishes selected outputs. |

## Qualification sequence

Pick the phase that answers the question raised by the change. For example, replacing a temporary at one private call needs the S1 observations and an S2 case where the temporary survives downstream compilation. Changing a separately compiled entry also raises S4 and S6 questions.

| Phase | What to establish |
| --- | --- |
| S1 · Read and ownership rules | Freeze accepted and refused programs with independent expected values, identities, lifecycle events and outcomes. State which observations require a real adapter. |
| S2 · One compiler opportunity | Find a legal case the current compiler misses or a measurable cost in its compile or native path. Identify the operation in the checked graph and in the emitted code. |
| S3/G2 · Agent authoring | Give independent authors matched tasks with equivalent library access. Use idiomatic handwritten Core as the control. Count source, context, repairs and validation across successes and failures. |
| S4/G3 · Reusable interfaces | Remove a required promise and an optional fact separately. Check diagnostics and caller invalidation after edits, stale or corrupt summaries, and growth that preserves effects. |
| S5 · Foreign calls and resources | Exercise grants, captures, partial effects, cancellation and who owns the resource at completion. Test scripted histories before real adapters. Follow the collection prerequisites in the [Nuclei study](../../docs/research/async-operation-contracts.md). |
| S6 · Calling convention and sharing | Compare equivalent complete clients, including adapters and retained code. Measure compile cost, native work and bytes for each compiler and target. |
| S7/G6 · Application | Run the feature-matched integration suite and measure the entire deployment, startup, RSS and throughput. |

## Semantic facts to compare

For each formal, record its origin, who can write through aliases, when the caller takes a snapshot, where a loan may escape, and who must release the object on each exit. Include writes during evaluation of later arguments and during callbacks. Copying a handle can preserve access to shared mutable storage. Moving a handle can preserve the address of a pinned pointee. When identity, atomics, volatile operations or disposal are observable, include those events in the expected history. [Read-contract controls](../../docs/research/read-contract-controls.md) · [Pinning and ownership controls](../../docs/research/pinning-and-duty-controls.md)

Core `val` and marked copies, ordinary Core formals with per-exit write-back and occupancy, and Surface snapshots have distinct rules. A Surface caller can give a Core callee a fresh scalar snapshot that the callee may mutate or consume. A take transfers the existing ownership obligation, including cleanup. Passing the representation in registers grants the caller only the permissions specified in the source. [Surface–Core interface](../../surface/CORE_INTERFACE.md)

A proposal to change read policy or require every value to be used exactly once needs an authoring comparison and an explicit language decision. Compare snapshots, reads from the original place and borrows protected against mutation. Compare strict linearity, capability-constrained generics and existing copyable scalars and outcomes. Include duplication, discard, branches, dependent loans and fallible cleanup. For timing a transport change, hold the selected semantics fixed.

## Reusable interfaces and physical entries

| Artifact | What a caller can rely on |
| --- | --- |
| Semantic interface | A separately checked caller needs a published promise or a dependency that rechecks the defining body. Recheck inferred promises on body edits. Record foreign grants and profile-specific outcomes, including portable refusal. |
| Binary interface | For a reusable binary entry, declare layout, symbols, compiler, target and adapters. A private convention requires control of its callers or a compatible adapter. Include function pointers, callbacks and foreign entry points. |
| Optimization summary | Record which body facts generated callers consumed. Invalidate those callers when the facts change, even if the public signature stays identical. Recheck source legality independently of optimizer profitability and fuel. |

For assembly, track the selected module and the declaring module's authority separately. Core checks the frame. The provider must honor its declared memory footprint, bounds and retention behavior. For shared generic bodies, compare monomorphization and selective specialization, counting descriptors, dispatch, adapters, relocations and required runtime code. Attribute scheduler and adapter costs to the clients that actually retain them. [Checked declarations](checked-declarations.md) · [Core plan](../PLAN.md)

## Preserve outcomes and publication

A host wrapper can reject input before calling a worker, and a Surface wrapper can reject a payload after the worker succeeds. Trace preflight refusal, ordinary refusal with its payload, Core fault, domain validation and successful publication separately. Include earlier writes to mutable views, allocation and release in the observations.

For example, initialize a host result word to a sentinel, then call a worker that writes a byte and refuses. The byte write survives and the result pointer retains the sentinel. Forwarding that pointer directly to a worker that writes its result early would publish a value on refusal. A direct-output proposal must establish the final publication point and account for aliases, lifetime and pinning. Compare exhaustion under the named stack and heap configuration. [Named host results](../bench/host-results/README.md)

## Small-result carrier candidate from the Fable review

The existing `--value-root` host entry returns a C structure with an `ok` flag and named fields. `Native.prepareCallable` can fuse selected wrappers. The historical staging cost in [issue 205](https://github.com/vive-code-lang/vive/issues/205) was reported at `4e50932`. To pursue the S2/S6 pilot, first find a remaining cost at an internal worker or package boundary and compare against the current pointer and value entries, embedding, inlining and link-time optimization. [Review corrections](../../docs/research/fable-second-review.md) · [Pilot rationale](../../docs/research/fable-direction-review.md)

Two unrestricted 64-bit results already occupy all `2^128` bit patterns in two words. Encoding a distinct failure needs additional state. Start with one unrestricted word and explicit status, or prove a bound that leaves a spare tag. Test status collisions, including `Err0`, ordinary refusal and faults, and inspect write-back and publication on each exit. Keep the canonical public entry and test the candidate behind its adapter.

Use cross-object callers with and without link-time optimization. Inspect the generated calling sequence to see where the target ABI places the aggregate. Measure native time, full object or library bytes, compiler CPU and RSS, and wrapper cost. Scope any adoption decision to the tested profile. [Paired specification workflow](../../docs/spec/README.md#choose-the-change-path)

## Solver and adoption limits

The [scalar](../Vive/Core/ScalarInputs/Rules.lean) and
[descriptor](../Vive/Core/ByteInputs.lean) rules apply writes to
[one row per input](../Vive/Core/FormalPlan/Rows.lean). A descriptor
can stay intact even when its bytes change.

The [direct scalar check](../Vive/Core/ScalarInputs/Uses.lean) treats
passing an input to a callee as a possible write. It agrees with
checking each position separately. The forwarding check follows every
matching callee position in order, even for an ineligible input.
A worker passes that input by value only if every position qualifies.
Calls with many windows share an index of the projected positions.
A source read can hold when the worker needs the input’s address.

The [frame check](../Vive/Core/CallFrame/Model.lean) and scalar forwarding
require every occurrence of an actual to remain unprojected and retain
the input. The [bounds check](../Vive/Core/Optimize/Elision/Provider.lean)
inspects every retained input in one pass. It accepts a projected window
when the callee retains its input and the caller restores the parent.
For other calls, the [bounds proof](../Vive/Core/Optimize/Elision/Frames.lean)
follows the callee’s instructions with the same frame solver. It tracks
words and extents, so writing an owner’s payload can preserve an earlier
bounds check even when the whole owner changes.
For a primitive, [the success footprint](../Vive/Core/ScalarForwarding.lean)
covers both ordinary exits. Without a write summary, every explicit
operand loses eligibility. If the primitive can reach other slots, every
formal loses eligibility. `clobbers_unlisted` proves per-slot agreement.

The [frame proof](../Vive/Core/CallFrameProof.lean) follows the same
steps for unknown replies and validated callees. With no callee promises,
a reply can change any actual. Both paths retain the frame size.
Element, vacancy and word proofs use the selected edge and its surviving
slots even when a scheduler or provider supplies the result.

The [forwarding walk](../Vive/Core/ScalarInputs/Forwarding.lean) marks positions on enqueue and reuses the marks for membership tests. If the budget runs out, only visited positions count. The [preservation check](../Vive/Core/CallFrame/Schedule.lean) uses the same queue for both exits. Clearing a mark allows a later invalidation to schedule that claim again. When the queue empties, [every surviving claim is valid](../Vive/Core/Preservation.lean).

A missing input invalidates each rule that needs it. Losing the last
rule for a position schedules its dependents. Each step either removes
a live rule or shortens the pending work, so propagation terminates.
[`Inputs.propagates`](../../proofs/lean/ViveProofs/Inputs/Greatest.lean)
identifies the rules backed by the greatest supported set. The solver
extracts their positions in declaration order, including repeats.

[`FormalPlan.closed`](../Vive/Core/FormalPlan.lean) gives an empty
plan or a fixed point. With distinct names, the planner skips a second
body scan. For repeated names it checks the first matching worker.
[`checkedPlan`](../Vive/Core/ScalarInputs/Plan.lean) proves agreement
with checking every position.

For distinct names, [`Inputs.word`](../../proofs/lean/ViveProofs/Inputs/Permissions.lean) identifies the greatest set of positions satisfying the [native scalar rules](../../proofs/lean/ViveProofs/Inputs/Bodies.lean). Those rules exclude slots whose addresses are needed. The [independent oracle](../../docs/research/results/object-model/root/README.md) exercises a finite dependency fragment.

Admission needs deterministic completion for its specified abstraction. Report infrastructure exhaustion as a tool limit. Optional optimization can fall back to checked code when its search runs out of fuel. Retire a pilot if existing Core or downstream compilation achieves the same result at lower cost. A semantic or ABI change needs paired specification review and fresh independent checks through the affected callers. Assess agent task cost at S3 and complete deployment behavior at S7.
