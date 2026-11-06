# Values, use contracts and predictable calling conventions

Reviewed on 2026-11-04 using independent Astra 6 xhigh and Claude Opus 5.5 xhigh
workstreams. Both endorse this staged plan with the corrections below. Original
reports, failed predictions and evidence remain preserved. The review selects no
new language default or production ABI.
[Review record](results/object-model/review.json) · [Controls and limits](object-model-controls.md)

The reviewers' final source pin is `ebbdd6eb9`. Integration also preserves
Jeff's later native-code audit at `a8dfe024b` and paired draft.78/contract89;
its new ambient floating instructions do not extend Surface's scalar connector.
The earlier experiments retain their original pins and were not rerun against
that incoming audit. Document integration is not native requalification.

Vive should investigate **separate, communicating judgments for data types,
semantic use and physical transport**. Let agents express their algorithm and
reusable guarantees. Let checked facts establish legal private transports, and
published contracts determine canonical conventions at adopted reusable binary
boundaries; private optimization choices need not be profile-invariant.
Reuse the Core analyses that already do part of this. The evidence does not
justify a new object-model rewrite or one universally optimal design.

## What the counterexamples establish

| Question or proposition audited | Finding | Consequence for Vive |
| --- | --- | --- |
| Are value-semantic moves necessarily costly? | Copy values, ownership transfer, user-defined C++ move operations and physical bit movement differ. In selected optimized probes, copy/call setup disappears and the retained body reduces to direct arithmetic. | Specify observable custody/copy/lifecycle operations separately from instruction selection. |
| Cross-package optimization is absent | The unannotated cross-crate call in probe_plain reduces to five-byte arithmetic at O3/LTO-off under rustc 1.87.0 / LLVM 20.1.1 on x86-64 Linux. The address-taken out-of-line leaf remains. A larger loop exposes real visibility differences; inline metadata and Thin/fat LTO change it. | Compare the strongest equivalent Rust controls and charge complete build/code size, not just one caller. |
| Taking an address requires pointer transport | A local address can be materialized inside an otherwise direct-value ABI. Caller identity and returned/retained loans are stronger obligations. | Infer per-use origins, capture and identity requirements; a global escapable-T bit loses necessary distinctions. |
| Readonly plus no retention permits a snapshot | Same-object comparison distinguishes fresh storage, and callbacks can mutate a shared object without retaining a new pointer. | Distinguish identity freedom, shallow representation stability and access through indirections. Pointer fallback cannot repair an invalid semantic freeze promise. |
| Does register transport imply copyable/nonlinear data? | The pinned Mojo lifecycle source distinguishes RegisterPassable and TrivialRegisterPassable; the former may require explicit destruction. Movable Pin<Box> handles can designate pinned storage. | Keep transport capability, ownership/disposition and exact storage stability separate. No Mojo execution was performed. |
| When can add lower to a direct integer result? | Checked outcomes, Fault, validation and publication remain observable. A direct result carrier is target-specific. | Retain status/outcome channels; trial carriers and forwarding behind an unchanged canonical boundary. |
| Should all values be linear? | No whole-agent comparison was run. Exact resource duties have a clear purpose; extra scalar disposition may help or hurt authoring. | Keep strict, capability-constrained and current copyable controls in one independent corpus. |

Modern LLVM distinguishes address information from dereference authority in
capture reasoning. Its readonly attribute concerns accesses through the formal;
it does not freeze every alias. OxCaml separately tracks locality, uniqueness,
linearity and inter-thread sharing. These are prior art for a multidimensional
contract, not evidence that arbitrary type/mode inference is trivial.

The tiny-caller observation and full retained controls are in the
[Astra packet](results/object-model/astra/README.md) and the separately
[qualified Root replay](results/object-model/root/README.md). The latter retains
the actual nm aliases and selected body; a five-byte caller does not mean the
opaque/address-taken ABI was rewritten or a runtime cost was measured.

The reviewed OxCaml reference also documents a soundness gap involving first-class
modules and extension constructors. Its mode system is prior art, not a blanket
soundness guarantee to import. Include erased/existential module packaging and
callbacks in the semantic-contract corpus; preserve their required capabilities
in reusable interfaces. This is source review, not an OxCaml execution.

Sources: [LLVM pointer capture](https://llvm.org/docs/LangRef.html#pointer-capture),
[OxCaml modes](https://oxcaml.org/documentation/modes/reference/),
[Cargo LTO](https://doc.rust-lang.org/cargo/reference/profiles.html#lto),
[pinned Mojo lifecycle source](https://github.com/modular/modular/blob/3efec3b45333a7e1ab395b6227c4a159db708ca5/Mojo/docs/site/manual/lifecycle/trivial.mdx).

## Three artifacts with different authority

1. **Semantic interface.** Nominal/domain types, access/custody, copy/discard
   capabilities, capture destinations, returned origins, stability intervals,
   outcomes and specified observable lifecycle effects. A reusable promise is
   explicit, or inferred then published and checked on every body change.
2. **Physical manifest, where a binary boundary is actually adopted.** Layout
   or resilience policy, compiler/target convention, symbols, adapters and
   versioning. Source packages need semantic contracts without immediately
   promising a stable binary package system. Internal function values need
   compatible artifact entries, not an eternal external ABI.
3. **Optional optimization evidence.** Additional body facts and bounded private
   variants. Removing this evidence preserves admission and observations;
   stale evidence must be invalidated or revalidated. It is trusted when used,
   even though its availability is optional.

A caller compiled using an optional fact still depends on its validity. A body
edit can invalidate that generated code even when the public semantic API is
unchanged. Required private mode inference may itself follow body constraints;
it belongs to semantic checking, not a profitability pass whose budget can
change whether the program is admitted.

Data-type inference must not depend on optimizer success. Type capabilities,
ownership/effects and callable bounds can still constrain operation typing.
Declared foreign/representation contracts and explicitly declared target variants
are semantic inputs, checked against their contracts. A profile may therefore
take its declared refusal while another executes trusted instructions. This is
different from letting inferred ABI classification or profitability choose
source typing. Compare each profile's declared observations; do not promise
blanket Reference/native trace equality.
An ABI chosen in advance from published facts does not need whole-program
visibility. Rewriting an existing ABI does need compatible callers or adapters.
Opaque foreign conventions retain their original shape.

This addresses the owner's guarantee question directly: when a declared use
contract and representation justify a word-shaped entry, select that convention
as ordinary lowering rather than hoping an inliner later removes references.
Optional optimization may improve private calls. It must not determine whether
the source means borrowing, copying, transferring or settling an obligation.
A logical borrow can carry a read-only representation in registers without
granting semantic ownership duplication or an extra destructor call. That is
conditional on the actual identity, lifetime and observation contract, not a
universal promise for all const-reference-like parameters or every target.

## Transport facts are not a new default read meaning

Specify the representation that a transport copies and the semantic interval
over which observations must agree. Plain shallow copying shares pointees;
deep cloning, refcount operations, volatile/atomic accesses and owner duplication
need their own laws. Stability begins at the specified snapshot or borrowing
point, potentially before later arguments execute.

For a chosen transport, a conservative sufficient schema includes appropriate
read stability, absence of distinguishing identity observation or retained
provenance, valid origins/lifetimes, alias separation and complete outcome/effect
preservation. It is not an iff theorem: unused fields or harmless identity tests
can make the schema conservative.

Callee-only copy-on-write does not preserve a snapshot when an allowed callback
changes the original and the callee never writes. Prove stability, copy before
the hazard, or use a representation with a complete mutation protocol. Rejecting
the call selects a different source contract. Swift's guaranteed borrowing
convention is not a universal callee-only copy-on-write guarantee.
[Pinned Swift SIL](https://github.com/swiftlang/swift/blob/6ebd99153d0a9e23fee341885944b4f7297572c4/docs/SIL/Types.md)

Nominal always-nonmovable types versus per-state/place stability also remains an
open source-policy choice. Movable-handle evidence does not choose a pinning API.
No default among snapshot, place observation and mutation-stable borrowing is
selected for new non-word parameters. Preserve Core `val`/marked input copies,
Surface scalar/copyable-outcome snapshots and byte-view permissions.
Ordinary unmarked Core word formals are not universally snapshots: their
declared per-exit write-back and occupancy still apply. A Core callee may mutate
or consume Surface's distinct caller snapshots. Literal, repeated and direct-field
actuals require the applicable preservation check. Do not replace these different
contracts with one global read mode.
Task-cost/repair evidence informs the choice; an explicit owner policy decision
is still needed before changing compatibility promises.

Stable, identity-appropriate reading may avoid a semantic snapshot copy under
its declared contract; it does not prove zero physical bit movement. Any such
physical promise needs a named shape/storage/target convention and qualification.
Take transfers the existing obligation without duplicating it; specified
transfer, lifecycle and cleanup effects remain. No unrequested semantic
duplicate/destructor or universal zero-bit-copy promise follows.

## Preserve outcomes before removing scaffolding

Ordinary refusal, before-entry refusal, Core Fault, payload/domain validation,
partial byte effects, aliases and specified allocation/release events remain
separate. A worker can write and then refuse; a wrapper can reject an otherwise
successful payload. Both can invalidate direct output forwarding. A forbidden
alias cannot be made legal by a later placement optimization.

The R3 controls demonstrate the sentinel failure for early-write forwarding and
the valid late-write case. They do not establish that the historical #205 cost
gap persists after current wrapper fusion. Inspect the current compiler before
choosing a pilot. Physical stack/heap exhaustion belongs to named profiles;
do not promise equal incidental OS exhaustion across optimization levels.

## Current Core already supplies the starting point

The independent source audit used 82a4227d. Core already has checked scalar SSA,
typed places, FormalPlan/ScalarInputs/InputPlan and value-input worker lowering.
Input promotion is not a missing feature invented by this study.
`ScalarInputs.checkCalls`/`preserves` also supplies body-derived admission for
specific repeated, literal and projected scalar actuals. This is correct in the
current closed checked graph, not a current defect. Inventory it separately from
optional native promotion: separately checked callers will need its required
promise published or the defining-body dependency explicitly rechecked.
Existing fixed-point closure and selected-plan validation theorems must not be described
as completeness for every concrete program behavior. `FormalPlan.closed` proves
empty-or-fixed-point and `buildPlan_closed` validates selected facts; these alone
prove neither a greatest fixed point nor complete abstract inference.

Incoming target-neutral lowering and typed assembly at e8e686e1 were reviewed
separately. An asm register constraint is not a source ABI class. Assembly and
native module substitution add implemented authority and trusted-effect
boundaries, introducing dependencies that any summary/cache must track. This is
not evidence that a complete asm-aware cache/invalidation system exists.
The ordinary checker validates a frame; trusted instructions remain
responsible for their actual footprint and nonretention. Reference or disabled
assembly refusal is a profile result, not native execution of those instructions.
Native module selection and declaring-module authority remain distinct.
The private asm frame still has obligations: refusal preserves its inputs and
publishes nothing; success publishes fresh results. Shape/grants are checked,
while actual instruction conformance remains trusted. This is specific to that
frame, not a rule erasing partial effects from ordinary Core calls.

A historically motivated output candidate is the #205 staging gap reported at
`4e50932` by its issue author, not a new measurement here. Re-inspect it against
current HostABI staging/guards and its optional by-value carrier before choosing
a pilot. Its recorded gap may already be recovered; it does not mandate output
work before every input/ABI task.

The adversarial review explicitly withdraws earlier Opus overstatements:
register passability does not itself exclude linearity; its preferred architecture
is not the unique solution; universal no-copy/take/output guarantees are not
established; and cross-profile trace equality does not cover declared variants.
The complete correction record and frozen misses remain beside the controls.

## Staged qualification

### Native host-access follow-up

Jeff's [native binding checkpoint](https://github.com/vive-code-lang/vive/commit/6eec9837595a3f6ec2249e9ed3bc1b176bea59cd)
adds a useful S2 boundary-cost candidate, tracked in
[#309](https://github.com/vive-code-lang/vive/issues/309). Its retained measurements
report regressions in cold many-index planning despite one shared native C backend;
they are upstream observations, not new measurements in this review. Keep the
matched-toolchain caveat and the successful correctness/allocation controls.

Source inspection at that revision shows that concrete hosts **already** get
hidden direct Rust accessor symbols through `HostView.Projection.direct` and
`Native.BorrowedABI.table`. Ordinary field reads still use the view's API table.
Therefore, first inspect which calls survive in the final linked loop; proposing
direct symbols alone repeats an implemented mechanism. Compare matched LLVM
toolchains, concrete versus generic table paths and bounded private specialization
before changing a source contract. Record caller/callee visibility, emitted call
counts, compile/rebuild cost and complete binary size alongside runtime cost.
This review ran no benchmark, inspected no final assembly and chose no winner.

The generated `HostView.Rust.protocol` trait gives accessors no stability/effect
contract. Rust also permits interior mutation through shared `UnsafeCell`
references ([official documentation](https://doc.rust-lang.org/std/cell/struct.UnsafeCell.html)).
Consequently, a shared reference alone promises no getter purity or stability
across calls and does not justify merging getter calls. Preserve dynamically
observed or interior state: do not invent readonly/purity attributes, cache fields
across callbacks, assume Rust record layout, or add eager reads as an optimization.
Any batching/snapshot alternative needs an explicit separately checked host
contract, including text/slice lifetime and when observations occur. Retain
generic dynamically dispatched access as a control. Test mutating getters and
callbacks, nested/concurrent calls with distinct host tables, refusal payloads,
borrowed views and held-out index counts. Surface's compact syntax must preserve
that same observation ordering. This is a candidate extension of the existing
S2/S5/S6 gates, without a default object-model or ABI decision.

### Declared members: implemented boundary evidence

The [#309 report](../../benchmarks/results/2026-11-06-rust-bindings/projections/README.md)
at `8563c838c` addresses the actual remaining no-LTO cost: direct Rust getter
symbols existed, but their bodies were opaque to the C worker. Declared members
move corresponding loads into native C. Rust checks stored types/offsets and
selected strides; a target-library probe recognizes supported String/vector
accessors. Unrecognized projections retain Rust calls. This is target-checked
binding information, not an assumption of a stable Rust container layout.
See [member contracts](../../core/Vive/HostView/Member.lean),
[projection lowering](../../core/Vive/HostView/Projection.lean) and the
[target probe](../../core/tools/rust_views.rs).

The map admits actual members only. Unlisted/computed getters retain their
original reads and effects; the fixture includes an observable Cell getter,
padding, nested records, enum transport and refusals. Member layout does not
freeze pointees, prove other accessors pure, authorize eager reads or permit
caching across callbacks. Both text policies now use complete-byte comparison
by observed length; default `INLINE_TEXT` remains false. Required source/custody
contracts and optional physical optimization stay separate.

These are Jeff's measurements, not Root remeasurements. The report retains
M5/Xeon, LTO-off and held-out controls; stock-Xeon two-field decisions still take
5.56 ns versus Rust's 4.32 ns. Planner allocation calls/bytes are unchanged, and
edit/restore rebuild timings are single observations. Root's separate
[Linux intake](results/surface-custody-context/core-projection-intake-summary.json)
and [later build/facts intake](results/surface-custody-context/focused-facts-edit-summary.json)
exercise their actual functional boundaries without reproducing those timings.

The later [PostgreSQL replay](../../benchmarks/results/2026-11-06-core-followups/postgres.md)
at `762a7a4f4` likewise retains two seeds and matched function placements:
long-identifier SQL takes 22–24% less time than the frozen compiler, while the
three short shapes remain 1.24–2.17× slower by the reported median ratios.
All splitter arms match the 28,000-case oracle; allocations/compile time are
outside that replay. Faster large scans do not settle small-call boundary cost.

Use this evidence in existing S2/S6 boundary experiments: expose checked
representation facts where they remove opaque loads, retain effectful fallback,
and measure tiny calls, held-out sizes, compilation and complete bundles.
Surface should reuse the binding without inventing a new read meaning or object
model. No new phase, ABI default, native theorem, whole-agent ratio or general
performance superiority follows. The active Surface task-cost trial need not
wait for another backend rewrite.

| Existing phase | Core work | Surface work | Exit / falsification |
| --- | --- | --- | --- |
| S1 contracts | Inventory current read/capture/origin/stability/output facts and trusted boundaries. | Freeze common programs under all read and linearity controls, including callbacks and ignored results. | Independent values, custody/events and exact rejection reasons; preserve SSH and the other resource profiles. |
| S2 pilot | Find one useful missed fact or boundary cost on current Core; inspect emitted code and downstream recovery. | Lower an identical declared contract; add no competing custody model. | Retire flow-sensitive promotion if no useful Core-specific opportunity survives at justified total cost. |
| S3 authoring comparison | Supply strong idiomatic direct-Core controls with equivalent library access. | Measure source, API/context, repairs, validation and failure-inclusive complete tasks in a frozen cohort. | Both minimum Surface/Core ratios at most 0.50, plus success/non-inferiority; this research establishes neither. |
| S4 modules/invalidation/compiler budgets | Structural finite-summary solver; explicit semantic versus optional cache dependencies. | Qualify inference diagnostics, incremental edits, stale/corrupt facts and context costs. | Optimizer fuel never changes typing; tool exhaustion is explicit, not a type verdict. |
| S5 boundaries | Exercise opaque calls, callback mutation, returned loans, asm/foreign grants and async custody. | Keep unsupported contracts explicit; qualify scripted then real adapters. | Native traces, cancellation/completion distinctions and exact provenance; no universal eventual-release claim. |
| S6 representation | Compare canonical entries plus bounded private variants, shared descriptors and result carriers. | Compare identical complete clients and deployment bundles. | Actual compile/native/size benefit, robust invalidation, fixed ABI contracts; no kernel-to-application extrapolation. |

Admission-relevant finite summaries should have a deterministic structural
completion bound for their abstract constraints. Keep termination, fixed-point
calculation and soundness/completeness claims distinct. A hard infrastructure
limit aborts the tool; it must not manufacture acceptance or turn optimizer
budget into a language verdict.

These phases carry evidence obligations, not a strict waterfall. Semantic
checking is required wherever a capability is admitted; S3 trials use independently
qualified features. Compare a large record with an opaque mutating callback under
each read policy, stack storage retained beyond its caller, aliased/pinned result
placement, and generic duplication/discard with dependent loans and fallible
settlement. Test effect-neutral graph growth, removed semantic promises, removed
optional summaries and stale/corrupt metadata separately. Compare shared generic
bodies with monomorphization/selective specialization rather than presupposing one
architecture. S6 compares qualified subsets; full application parity and complete
deployment acceptance remain S7/G6.

Related existing work: #73/#74/#75 contracts/host/traversal, #76 whole-agent
costs, #77 invalidation/compiler budgets, #78 resource adapters, #79 matched
representations, #80 deployment, and Core #205/#239 boundary controls. Actual
semantic or ABI adoption still needs paired specification review. No production
syntax, default object model, native-refinement theorem or new performance win
is delivered by this research plan.
