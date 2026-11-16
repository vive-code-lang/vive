# Value use and call transport: Core qualification plan

This additive plan follows the [joint research review](../../docs/research/value-use-and-call-transport.md).
It changes no source contract, ABI, default copying, resource settlement or
assembly authority. [Independent controls](../../docs/research/object-model-controls.md)
retain their exact source/tool pins and evidence limits.

## Start from the implemented compiler

Inventory checked SSA/places, call inputs/outputs, FormalPlan/ScalarInputs,
native input plans and worker prototypes before adding another analysis.
Current Core already promotes suitable inputs. Native inlining and instruction
selection remain downstream work; the target-neutral C policy stays intact.

Core tracks the SSA contents and original home of a borrowed object separately.
The optimizer folds shared reads and record projections at the use, preserves
the original address for returned loans, and passes an incoming shared reference
as a pointer value between C workers. The checked-optimizer receiver exercises
two equal copies whose contents later diverge, joined references with different
roots, nested returned fields, and word-bit demand through a helper.
[Implementation](../Vive/Core/Optimize/Borrows.lean) ·
[Executable cases](../tests/integration/checked_optimizer/accesses.vive)

Inventory `ScalarInputs.checkCalls`/`preserves` first: its body-derived facts admit
certain repeated, literal and projected scalar actuals in the current closed
checked graph. That is deterministic semantic checking, not optional ABI
profitability or a current defect. Separate callers require a published promise
or an explicit defining-body recheck dependency before relying on those facts.
Native module selection and declaring-module foreign/assembly authority are
distinct. The ordinary checker verifies an assembly frame; trusted instructions
remain responsible for their actual footprint, bounds and nonretention.

Map each available fact to its owner, validity interval, importer and observable
meaning. Separate data types from custody/access/copy/discard obligations and
physical placement. Operation typing may depend on capabilities and effects;
optimizer success may not decide source legality.
Declared foreign/representation contracts and explicit target variants remain
semantic inputs. Check each profile's declared outcome, including portable
refusal; infer no universal equality across variant graphs.

## Qualification sequence

| Phase | Action | Evidence required before adoption |
| --- | --- | --- |
| S1 | Freeze read-policy and custody counterexamples | Exact accepted/refused programs, values, identities, lifecycle events and outcomes; model/adapter limits explicit |
| S2 | Select one current-Core opportunity after code inspection | A useful missed legal case or justified compile/native cost; no pass justified by extra fact counts alone |
| S3/G2 | Supply strong direct-Core controls for matched agent tasks | Equivalent library access, complete source/context/repair costs and independent behavior; no generated Surface lowering as baseline |
| S4/G3 | Publish closed semantic interfaces and qualify invalidation | Required promise removal, optional fact removal, stale/corrupt summaries, effect-neutral growth and deterministic diagnostics |
| S5 | Extend opaque/callback/resource boundaries in stages | Scripted histories first, then real adapters; exact grants, captures, partial effects and completion custody |
| S6 | Compare physical conventions and code sharing | Matched native behavior, useful work, complete compile cost and retained roots; canonical adapters and bounded variants |
| S7/G6 | Qualify a complete feature-matched application | Full integration/feature suite, deployed bytes, startup/RSS and throughput; kernel results cannot substitute |

These are evidence obligations, not a waterfall that postpones required
checking. Keep the collection prerequisites and scripted-then-real adapter
sequence from the Nuclei study. No scheduler/runtime becomes a pure-kernel root
because the research mentions asynchronous work.

## Semantic facts to compare

Use per-parameter/use facts for origins, capture destinations, address/identity
observations, validity, exact storage stability, semantic copy/discard duties and
outcomes. A single escapable-T Boolean conflates different requirements.
Declared nonescapable view/region types may complement these judgments where
containment needs them; no new universal source category is selected.

Keep snapshot, place-observation and mutation-stable borrowing as distinct
policy controls. Specify the shallow representation footprint and the semantic
observation interval, potentially beginning before later arguments execute.
A copied handle can keep referring to shared mutable data. Identity, provenance,
atomic/volatile operations and lifecycle behavior require their own preservation.
Pointer fallback cannot repair a violated semantic freeze promise. Callee-only
copy-on-write cannot protect a snapshot from another allowed writer.
Different read policies can admit different programs or return different values;
that comparison chooses semantics and is not an equivalent-contract performance
trial. A transport optimization must preserve the selected contract.

Compare strict all-value linearity, capability-constrained generics and existing
copyable scalar/outcome semantics. Include duplication, discard, branching,
dependent loans and fallible settlement. Take transfers the existing obligation
without duplicating it; specified transfer, lifecycle and cleanup effects remain.
It grants no universal zero-bit-copy promise or unrequested duplicate/destructor.
Compare nominal nonmovability with per-state/place stability;
moving a handle need not move its pinned pointee. Test stack storage retained
beyond its caller and pinned/aliased result placement before selecting an API.
Preserve Core `val`/marked copies, Surface scalar/copyable-outcome snapshots and
view permissions. Ordinary unmarked Core word formals keep their declared
per-exit write-back and occupancy; they are not universally snapshots. Surface
supplies distinct caller snapshots that a Core callee may mutate or consume.
Cost/repair evidence and an explicit owner policy decision precede any new default.

## Reusable interfaces and physical entries

Maintain three different artifacts:

1. Required semantic promises, explicit or inferred then published/pinned and
   checked whenever the defining body changes.
2. A physical manifest only where an actual reusable binary boundary is adopted:
   named compiler/target convention, layout/resilience, symbols and adapters.
3. Optional body-derived optimization evidence, with dependencies and validation.
   Availability is optional; evidence actually consumed by the compiler is trusted.

Invalidate generated callers that consumed changed body facts even when the
public semantic API stays identical. Required private mode inference can follow
body constraints, but must remain independent of optimizer profitability/fuel.

Source-package checking does not require promising a stable binary package
system today. Internal callable values need compatible entries in their artifact.
A pre-agreed direct entry needs its published contract and named ABI, without
enumerating callers. Rewriting an existing entry or routing a private variant
requires appropriately controlled callers or compatible adapters;
opaque foreign pointer conventions keep their shape. Register operands in
trusted assembly are not source object-model classes.

A proven word-shaped entry can be a guaranteed lowering choice from the
declared use/representation contract, rather than an optimizer hope. Carrying
a borrowed representation in registers grants no duplicate owner or destructor.
Other types/observations may still require original places or indirect transport.

Compare shared generic bodies, monomorphization and bounded specialization.
Charge descriptors, dispatch, adapters, symbols and relocations. Preserve any
promised callback identity. Do not add a mandatory runtime to obtain sharing.

## Preserve outcomes and publication

Do not generalize one profile's Boolean into every call's result meaning.
Preserve success, ordinary refusal payloads, preflight refusal, Core Fault,
Surface domain validation and selected-output publication. An early-writing
worker can violate a wrapper's refusal sentinel; a wrapper can also reject an
otherwise successful payload after the worker returns. Partial input effects
and specified allocation/release observations survive either transformation.

Direct output forwarding needs an applicable argument for aliases, lifetime,
pinning and the complete commit point. It cannot legalize a formerly forbidden
alias. Compare target result carriers behind unchanged canonical entries.
Physical exhaustion is qualified under named profiles, rather than promised
identical across incidental stack/heap layouts.
Inspect the historical #205 candidate against current HostABI.byValue and
staging/guards first. The issue author's older measured gap is a lead, not
evidence it survives today or a mandate to reorder all compiler work.

## Small-result carrier candidate from the Fable review

The [second review corrections](../../docs/research/fable-second-review.md)
identify an existing host implementation: `HostABI` already emits `--value-root`
status/word structures, and `Native.prepareCallable` fuses selected wrappers.
A new pilot must demonstrate a missed internal worker or package boundary,
comparing those controls plus embedding/inlining and LTO first. Ordinary bool
workers, faulting int workers and host `ok=false` do not have interchangeable
status obligations. Conservative pilot restrictions are not new language rules.

The [independent review and corrections](../../docs/research/fable-direction-review.md)
adds an S2/S6 pilot candidate, not a mandatory priority or default change. Inspect
existing `WorkerPrototype`, `CallOperands` and `HostABI.byValue` first: selected
inputs already pass by value. Do not characterize every current worker as
pointer-only or assume an older no-LTO gap survives current code.

A two-word carrier cannot encode two arbitrary full words plus a distinct failure
without restricting the state space. Start with **one unrestricted word and an
explicit status**, or a declared, proved bounded tag/payload representation.
Preserve ordinary refusal versus Fault, Err0, original input write-back, aliases,
selected output publication and unchanged public sentinels. Keep wider/pointer
entries and canonical adapters available. Result placement follows the named
target ABI and declared contract, not optimizer success.

Freeze independent boundary values and fault/status collision counterexamples;
run actual cross-object callers with and without LTO against current worker and
host-wrapper controls. Measure native time, full object/library bytes, compile
CPU/RSS and wrapper costs. A C aggregate is not universally a register return.
A local win may justify a named target profile; it establishes neither a universal
ABI nor complete deployment superiority. Follow paired-spec review for adoption.

## Solver and adoption limits

Current FormalPlan.closed proves empty-or-fixed-point; buildPlan_closed validates
selected facts. These alone establish neither greatestness nor complete abstract
inference. The independent finite probe is useful evidence for its tested
dependency fragment, not a replacement theorem or a missed-promotion finding.

Admission-relevant finite constraints need deterministic structural completion
for their specified abstraction. Keep termination, fixed-point, soundness and
completeness statements separate. Optional optimizer fuel may lose opportunities
while keeping checked baseline code. Infrastructure exhaustion is a tool-limit
result; it must not manufacture a typing verdict or waive a required promise.

Retire the flow-sensitive pilot if current Core or downstream compilation
already supplies the useful result more cheaply. Actual semantic/ABI adoption
requires paired specification review and new independent full-flow evidence.
No current research result establishes a new native-refinement proof,
whole-agent minimum 2x or complete deployment win.
