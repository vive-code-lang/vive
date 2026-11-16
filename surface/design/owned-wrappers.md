# SF-007: private one-owner products

The bounded implementation admits one ordinary private child resource and zero
to four scalar/Bool metadata fields. It preserves the child's declared terminal;
copyable records keep their existing snapshot path. Public owner ABI, propagated/general owning outcomes, nesting, loans and
general resource adapters remain separate.

| Delivered slice | Rule | Qualification |
| --- | --- | --- |
| Local construction and destructive unpack | S-RECORD-012 | [f4d13eec2](../tests/records/owned-wrappers/source-candidate/QUALIFIED.json) |
| Private consuming inputs | S-RECORD-013 | [ea8771b75](../tests/records/owned-wrappers/take-helpers/QUALIFIED.json) |
| Named private returns | S-RECORD-014 | [5617725a0](../tests/records/owned-wrappers/returns/QUALIFIED.json) |
| Existing raw-child factories | S-RECORD-015 | [0aa1286f3](../tests/records/owned-wrappers/factories/QUALIFIED.json) |
| Exact-child product conversion | S-RECORD-016 | [4da4a0ed0](../tests/records/owned-wrappers/rewrap/QUALIFIED.json) |
| Direct private call returns | S-RECORD-017 | [4b6e8a81a](../tests/records/owned-wrappers/call-returns/QUALIFIED.json) |
| Immediately matched owning results | S-RECORD-018 | [b826f28cc](../tests/records/owned-wrappers/result-candidate/QUALIFIED.json) |
| Stored owning results | S-RECORD-019 | [883cf08c7](../tests/records/owned-wrappers/result-stored/QUALIFIED.json) |
| Private consuming carrier inputs | S-RECORD-020 | [3523a9d2c](../tests/records/owned-wrappers/result-consumers/QUALIFIED.json) |

These are finite, separately pinned gates; reused provider/numeric cases and
informed faults are not additive independent histories. No whole-agent token,
native correctness or deployment-performance theorem follows. Private consuming carrier helpers are delivered. The next
[owning-result stage](owned-result-factories.md) considers whole-carrier returns
after Source consumed-terminal-error coverage.

## Original intake and implementation rationale

The intake below is retained as design history. Its gap descriptions and broader
metadata recommendation precede the narrower delivered profiles above; they are
not the current admission rules. Use the paired spec and qualification records
for current behavior.

Source intake at `3f82b0fd60cc9ef90ee273f5e5442b988cbbc358`, reviewed against the current Core examples and checker/native implementation. This stages SF-007/S5 beyond the now-qualified local constructor/unpack slice; production grammar is not frozen. The preceding copied-field slices retain their own qualification records.

**Recommendation:** a private, monomorphic wrapper containing exactly one existing ordinary resource plus copyable scalar/record metadata. Construct by transferring that exact owner; pass/return only through explicit consuming private helpers; open by destructive whole-wrapper unpack; finalize the extracted owner through its existing declared terminal. Keep public entries scalar wrappers. This is useful language progress but substantially more work than removing the current record-field fence. Preserve every existing copyable record snapshot and ABI byte-for-byte.

## What already exists below Surface

Core `core/examples/owned-records.vive` defines `Reading(sensor:word,samples:owner)`, packs/unpacks it and stores it in the existing generic vector. `core/tests/integration/place_values/values.vive` includes `Pair(left:owner,right:owner)` plus transfers/projections; `core/tests/integration/linked_calls/aggregate.vive` is a minimal owner pack/unpack witness. These are existing source controls, not fresh execution from this intake.

`core/Vive/Core/Check/Resolve.lean:fieldsFor` checks exact field types, arity, unique source/destination slots and defining-module access. `core/Vive/Core/Check/SlotEffects.lean` consumes input field slots on pack and the record slot on unpack, requiring vacant destinations. `core/Vive/Core/Reference/Primitive.lean` implements the same occupancy transfers. `core/Vive/Core/Native/Instructions.lean` has pack/unpack rendering; `core/Vive/Core/CLayout/Types.lean` orders concrete field layouts and transfers actual typed descriptors. No new Core instruction appears necessary for a private concrete wrapper.

Core transport is not lifecycle policy: `core/Vive/Core/IR/Declarations.lean:Ty.useParams` requires declared/valid copy capability, and `Ty.dropStep` refuses implicit disposal of a declared resource; `core/Vive/Core/Disposal/ResourcePath.lean` follows nested resource obligations. A buffer can have memory disposal while a Surface resource wrapping it still owes its declared close/finish effects. Do not lower an owner to an ordinary copied word or substitute generic Core drop for that terminal.

Concrete limitations: `core/Vive/Core/CLayout/Types.lean:typeDependencies` rejects inline opaque host-owned fields in its first host profile, and `core/Vive/Core/Check/Operands.lean:validType` excludes stored borrowed references/views. Thus ordinary owned buffer/descriptor wrappers have no identified instruction blocker; host-owned opaque wrappers and stored loans require separate Core/profile decisions. Concurrency, thread affinity, pending operations and parent/child lifetime graphs are not supplied merely by pack/unpack. Coordinate any actual Core change with Jeff.

## Actual Surface gaps and minimum staging

1. **Separate capabilities first.** `model.py:RecordType` describes a closed scalar product; `checking.py:prepare_records` rejects resources and computes scalar leaf types. Preserve that path. Introduce an explicit checked ownership classification/representation for the new wrapper, with transitive owner duties and exact nominal field identities; no grammar choice is selected here. Do not teach the old word-leaves-v1 ABI to transport owners.
2. **Custody before convenience.** `checking.py:owns` recognizes resource-bearing outcomes, not records; `ownership.py` tracks direct owner bindings and selected outcome duties. Extend the private wrapper judgment to transfer exact duties at construction, helper calls and unpack. Duplicate arguments, ordinary assignment, implicit discard, scope escape and branch joins must fail. Unpacking consumes the parent; no owner-field projection, partial move or field replacement initially. Existing copyable metadata remains snapshot-copyable outside the wrapper.
3. **Typed lowering.** `lowering.py:record_value/guard_record` and `shared.py:ProcedureEmitter.call/procedure` currently allocate/copy flattened record words. A linear wrapper needs typed Core slots/declarations and pack/unpack/move, without the current record argument snapshots. Whole-wrapper transfer must update the cleanup target; active traps must explicitly unpack and invoke the declared owner terminal exactly once. Preserve pre-entry refusal, success and consumed-error custody separately. This touches shared.py: coordinate Jeff's ownership before editing it.
4. **Keep boundaries narrow.** Update checking, inference and module/API classification to publish the required private helper access contract; refuse public owner-wrapper ABI and standalone JSON, inferred owner duplication, wrapper-bearing sums/generics/collections, host/views, pending/operation profiles and using-scope synthesis initially. Existing entry_layout.py must continue excluding owner/resource graphs. Authored-origin/public-facts support stays unavailable. No automatic wrapper destructor is inferred from physical record fields.
5. **Then grow deliberately.** After one-owner transfer/unpack and explicit cleanup qualify, add a second resource with explicit dependency/LIFO disposition; only subsequently consider selected owning outcomes, nested wrappers, retained wrapper edit access or generic containers. Those are additional stages, not implicit consequences of SF-007 stage one.

## Independent acceptance packet to freeze before implementation

Use literal output/error words plus exact owner IDs, ordered events, finalizer counts and terminal occupancy. Include transfer through two helpers; metadata preserved through transfer; destructive unpack then close; acquisition refusal with no wrapper; operation Err0 retaining custody; consuming Err0; trap before construction and after transfer; cleanup error under explicit policy; and successful/error branches joining with identical exact duties. Negative actors: duplicate construction/call, use of source after move, unpack twice, drop/reassignment of a live wrapper, use-after-close, borrowed field escape and unequal branch custody. An admitted wrong-owner or duplicate-finalizer fault must fail the unchanged independent event oracle.

Start executable qualification with the real owned-vector provider plus one existing instrumented resource provider, retaining Core/Reference/native observations separately. Extend the same protocol ideas to **files** (buffered metadata does not erase close/flush), **locks** (guard transfer does not erase release/affinity), **transactions** (rollback/commit responsibility and uncertain outcomes), **buffers** (failed insertion preserves custody), and **SSH** (channel before session). These are acceptance examples; existing adapters are not assumed for every family. A one-owner wrapper cannot establish two-resource dependency order, async cancellation or transaction durability.

This follows `docs/vive/17-first-principles.md` (terminal duties separate from memory reclamation) and `docs/research/value-use-and-call-transport.md` (semantic use, canonical transport and optional optimization evidence are distinct). It does not select universal scalar linearity, a new snapshot default, an object-model rewrite or a size/token-performance claim. First gate is correct custody and explicit disposition; cost comparison follows an equally factored Core control.


## Current Surface binding limits

The child's declared terminal must still resolve to an external checked `OwnerCall`
which takes exactly this nominal owner on both exits (`checking.py` and
`Emitter.owner_cleanup`). Ordinary Source edit/take helpers remain supported,
but a Source-body function cannot simply become this declared terminal. Resource
physical mappings are inferred from that external terminal, and the external
owner binder rejects arbitrary constructible nominal products. Preserve those
checks; do not forge provider metadata to make a new product look opaque.

The initial implementation therefore uses a separate private resource-product descriptor
with an independently known Core nominal and explicit delegation to its child's
already checked terminal. Generate a consuming internal Core terminal which
unpacks the wrapper and calls that terminal, consistently in both emitters.
Arbitrary Source-body terminal definitions remain a separate extension. A new
wrapper constructor also needs a checked construction/transfer judgment: the
existing rejection of Source acquisition/new-owner Result bodies must not be
relaxed for every owner helper. Existing retained/consumed input helpers stay.

## Preserve lifecycle policy in the Core boundary

A plain Core record containing a buffer may inherit memory disposal. That is
insufficient for a Surface resource whose declared terminal also closes, flushes,
unlocks or commits. The first wrapper should therefore preserve a non-forgettable
Core resource boundary when its underlying physical buffer alone would permit
`drop`. [The matching resource control](probes/owned-resource.vive) uses the same
buffer/metadata shape; [implicit wrapper drop](probes/owned-resource-drop.vive)
must be refused. Destructive unpack remains explicit. After unpack, Source still
owes the child's exact declared terminal: this control does not prove arbitrary
finalizer policy or turn physical buffer disposal into SSH/session cleanup.

Before source spelling is chosen, resolve how the wrapper declares its terminal
and how trap cleanup delegates to it. Do not infer a destructor merely from field
layout. Metadata evaluation and guards must finish before committing construction;
a failure before pack leaves the original owner duty, while a failure after pack
must settle the wrapper's transferred duty. Calls should retain existing argument
evaluation/custody timing, not consume an early owner argument before later
metadata expressions have been checked. Freeze these histories independently.

## Execution order and coordination

1. Freeze a semantic ownership ledger and an exact Core representation witness
   before choosing source spelling. Distinguish memory disposal from the declared
   resource terminal; neither may erase the other.
2. Freeze independent exact-instance/event histories and static refusals before
   modifying Source checking or lowering. Retained-error and consumed-error,
   error zero, cleanup failure, traps and terminal occupancy remain distinct.
3. Keep copyable records on their existing path. Introduce owned classification
   and ordinary custody admission before convenience constructors or projection.
4. Add typed Core lowering with destructive pack/unpack and explicit terminal
   cleanup. Coordinate `shared.py` with Jeff before edits; publish any actual Core
   host-layout blocker with a minimal fixture instead of assuming it away.
5. Qualify private helpers and scalar wrappers through Source/Core/Reference/native
   using both emitters. Only then consider module/tool exposure and larger shapes.

The first acceptance gate is correctness and duty preservation. Compare the
complete authored Source plus contracts/tools with an equally factored Core
control afterward; retain failures and runtime/compiler/bundle costs separately.
No minimum2x, native-size or universal resource gain is inferred from the design.


## Replayable concrete Core control

[The concrete-buffer probe](probes/owned-buffer.vive) and its
[two literal expectations](probes/owned-buffer.json) exercise the intended typed
buffer representation with explicit unpack and vector terminal. It is a small
informed representation control, not an implemented Surface wrapper or evidence
that generic memory disposal fulfills a declared resource contract. The control
uses concrete buffers; opaque-host and stored-loan blockers above remain.

From the repository root, `core/.lake/build/bin/vive check
surface/design/probes/owned-buffer.vive` checks its ordinary Core admission.
Reference/native replay and retained receipt requirements apply before using these controls
as a milestone qualification; the independent owned-wrapper event corpus remains
separate and must be frozen before production code.


[The proposed eight-history semantic ledger](../tests/records/owned-wrappers/README.md)
is manually specified abstract acceptance work, not executable Source or native
qualification. Its IDs describe logical duties across reallocations, not physical
addresses. A same-type wrong-route call is not universally a static error: the
conditional instance-coupled case requires a separately declared association;
otherwise detect an admitted policy fault with an independent event oracle.
Duplicate consumption and use-after-consume remain separate static obligations.

## Internal descriptor study at `dc2ca1023`

The [descriptor at this revision](https://github.com/vive-code-lang/vive/blob/dc2ca1023/surface/compiler/owned_products.py) kept the product’s logical fields separate from its physical Core fields. It derived the child’s terminal from a checked resource declaration and retained metadata domains and bounds. The frozen descriptor recorded checked projections for that study. The current [owned-product query](../../core/Vive/Surface/Ownership/Product.lean) derives its worker interface from the checked Surface program and provider. [Physical carriers](../../core/Vive/Surface/Ownership/Carriers.lean)

The experimental generator accepts that descriptor through `plan_for_product`.
The replay at `dc2ca1023` passes the two original Core-generation histories through
two Reference/four native observations. Its same-API field-order fault and static
wrapper-drop refusal remain separate. This is a reused representation gate, not
new Source construction, metadata-value guards, custody execution or grammar.
The earlier whole-prototype-pin refusal at `920955d2d` is retained separately;
the corrected test preserves the original physical-worker prefix. Next qualify
consumed terminal errors using the new independent packet at `ef5a21d84`, then
integrate constructor transfer and destructive unpack into Source custody/lowering.

## Qualified local Source connector

S-RECORD-012 now implements private local constructor transfer and destructive
unpack, with zero to four scalar/Bool metadata fields. At `f4d13eec2` the normal
CLI, both emitters, Core, Reference and native pointer/value roots pass the four
frozen Source histories and separate static/fault controls. The corrected full
Source checkpoint passes 2,082 methods; the earlier optional-registry failure
remains separate. [Current status](../tests/records/owned-wrappers/source-candidate/STATUS.md).

Private wrapper inputs/results, nested record metadata, scopes and broader
resource profiles remain later steps. The next independent packet targets only
consuming private helper inputs with scalar/Result outputs; it must preserve
callee-entry and post-unpack trap cleanup before any wrapper-result extension.
