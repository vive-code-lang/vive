# S033 candidate: consume copyable library record payloads

Future implementation proposal. No target/build/Git/network work by this agent.
Suggested subject: `feat(surface): consume record payloads at pure match sites`.

This unlocks an existing library composition: a scalar resource client consumes
Result[Pair,Code] or named Have(Pair)/Short data through an expression match while
retaining ordinary/keep duties. This is not another caller-header extension.
Existing private Result[Record,Code] caller headers with OWN expression matches
remain excluded exactly as S032; the producer helpers here have ordinary bodies.
General while-body compound composition is a smaller alternative but chiefly
opens another context. Generic traversal Plan integration remains separate.

## Exact two-file seam and every shared-predicate caller

Ownership.Model.copyableMatchField currently admits record fields only when
resources, ownerTypes and privateCarriers are all empty. Its new condition keeps
that resource-free path, also permitting the SAME validated scalar-leaf record
shape when real Source resources are nonempty. Mapping-only contexts without
resources still deny. copyableRecordShape itself is unchanged: finite validated
scalar-leaf record width, no physical owner/carrier mapping. Resource nominals
are not records; owning products/carriers, host/views and nested outcome fields
cannot pass this predicate. A word-sized handle is not a copyable record.

All current users:

* Elaboration.Expressions uses the predicate on every outcome input field.
* Aggregate.matchValue uses it on every typed input field before binding lanes.
* Model.copyableMatchResult uses it for result eligibility. Resource-record
  results already admitted through its following resource branch, so this
  refactoring changes no result category. Resource-free/mapping behavior stays.
* Ownership.Check's field check now calls the SAME predicate instead of isScalar.

Only Model and Check change (31-line IMPLEMENTATION.patch). No Elaboration,
Aggregate, layout, Model type shape, Core IR/native ABI or provider adapter edits.
Elaboration still rejects unvalidated mapping-only contexts, host/view/task
contexts; actual Source resource pipelines still require exact typed-site purity
and ownership checking. Shape classification is not admission authority.

Existing pure helper traversal/modes, private/public caller headers, nominal
bindings, ordinary duty eligibility, ordered sameState, scope/count/result caps
and full cleanup snapshots are unchanged. Aggregate.bindFields already snapshots
the entire field word vector; selected value guards/layout padding and complete
ownerFailure/ownerParent/ownerScopes restoration are already shared mechanisms.
No native proof or performance claim follows.

## Frozen main packet and independent expectations

Four complete result/named control/candidate Sources and16 CASES rows are stable.
Two-input run_plain/run_keep return Result[Score,Code]. library_value->produce
returns Result[Pair,Code] or Choice, saves the result, retags its original local
and returns the saved vector. Controls statement-match the library call;
candidates value-match it, reducing the bound Pair through an existing pure
value-parameter helper. No public aggregate entry or borrowed/owning ABI is added.

Per shape, eight rows cover ordinary record payload29, alternative result Err0
payload17 or named Short7 payload73, both unselected-invalid branches, selected
record/scalar-arm guard traps, keep normal and keep finalizer Err4. B/A physical
closes occur once, no C/D opens, no owners remain. Traps use BErr64/AOk1 raw
cleanup and preserve output sentinels. Callback provider configurations are
input-only and unchanged. The kept-vs-retagged producer snapshot affects the
observed scores (Err0 must not become Err3; Short7 must not become Short9).

Expected old baseline: controls admit; candidates refuse S_UNSUPPORTED at the
existing record-payload field gate. These are unrun expectations here. Root owns
all actual baselines/builds/qualification; preserve first failures honestly.

## Independent continuing refusals

FENCES.json supplies four COMPLETE pairs: wrong record nominal (S_TYPE), raw
resource nominal payload, exact existing owning-Result record producer/consumer
control using core/std/owned_vector.vive, and a transitive effectful library.
The effect control has only statement matches and proper public spawn authority;
the expression candidate must hit the existing STRONGER lexical task-authority
S_UNSUPPORTED gate. Do not claim it reached callee purity. Actual control admission
is required before refusal credit; no historical bytes/receipts are rewritten.

Tiny RawMapping.lean is ready: genuine Frontend resource-free record-payload
admission supplies actual type/layout facts, then negative mapping-only contexts
must fail copyableMatchField. It fabricates no resources, checked function or
admission proof; the map additions are explicitly invalid negative inputs.
Existing record/outcome Unchecked fixtures remain independent source/metadata
controls. No exact historical record-payload refusal was selected for adoption;
this is a new actor cohort. The five peer metadata/API files are owned by the
runtime agent and are not modified by this drafting agent.
