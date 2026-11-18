# Future closed-value helper parameters

Source-only future candidate after S030 publication. No permission to implement,
no tracked changes, builds, targets, network or output calibration. Suggested
subject: `feat(surface): admit copyable value parameters in pure helpers`.

S030 deliberately leaves checkPure helper parameters ALL scalar. Reuse the same
checked traversal and already admitted closed copyable type shapes, adding an
INDEPENDENT optional parameter predicate. Its NONE default must remain env.isScalar,
not scalarOrResult and not the existing optional result/local-value predicate.
Supplying only S030's valueAllowed must not grant Result/record/outcome parameters.
Ownership alone opts in with its exact closed-value predicate. Numeric templates,
public schemes and other omitted callers retain ALLscalar parameter semantics.

The opt-in must ALSO require every actual FunctionDecl parameter mode `.value`.
Read this from the admitted declaration, never infer it from copyable types or
physical word representation. Scalar modes are already value-only in
Elaboration.lean:59 (S_RESOURCE), and copyable outcome modes are already
value-only at55 (S_UNSUPPORTED). Private record parameters lack that analogous
non-value guard, so an explicit new purity check is necessary for records.
ParamMode is exactly value/view/edit/take; there is no separate Surface borrow
mode. Views, edit, take and borrowed/host/owner types gain no alias authority.
Default-none purity checks can preserve their exact existing mode behavior;
only the new Ownership parameter opt-in requests the explicit value-mode guard.
This does not narrow an existing valid scalar Source helper, whose non-value
modes already fail elaboration.

A two-file implementation can add parameterAllowed:Option(Ty->Bool):=none to
Templates.checkPure, independently derive admittedParameter=env.isScalar by
default, use it for f.params, and conditionally require `.value` declaration modes
when parameterAllowed is Some. Existing valueAllowed still governs result/locals.
Ownership.Check's one call passes Some(pureMatchValueType types) for BOTH separate
predicates. Keep effects, external/provider traversal, ordinary body and exact
nominal/copyable shapes unchanged. No Ownership import into Templates, second
checker, Model/lowerer/Core/ABI/grammar change is needed. A later implementation
must preserve default diagnostic text and distinguish new admitted value parameters
where it changes specialized wording.

The separate certifyScalarMatchSites CALLER boundary remains: any function with
its OWN expression match must still have scalar/scalar-Result value parameters
and scalar/scalar-Result result. Aggregate-parameter helpers in this draft have
ordinary arithmetic/statement matches/constructor/relay returns, never their own
expression match. Public entry signatures stay scalar. This is no aggregate
public ABI, generic parameter widening or owner-bearing input permission.

## Existing snapshot machinery, verified from source

Body.call evaluates each composite actual and copies EVERY operand lane into a
fresh scalar temporary before Lowering.invoke. defaultLayout emits .value word
carrier inputs as Core val slots. compileBody copies any assigned composite
parameter into local homes before its reassignment. Aggregate bindResult copies
mutable homes so saved locals do not alias later whole-value replacement.
Existing records/bindings/nested.vive already saves and overwrites an incoming
record; records/native-outcome-inputs/source.vive does the same for Report/Result.
These are current mechanisms, not claimed new qualification. No field mutation
is invented by this packet: only established whole-value assignment is used.

## Four complete Sources and sixteen manual histories

record-control/candidate and named-control/candidate declare private Pair and
Choice{Short(Positive),Have(Pair)} respectively, with two public scalar entries
run_plain/run_keep(gate:Gate0..1,mode:Mode0..2)->Result[Score0..999,Code0..63].
Their source/common helpers are identical. Controls compute a scalar reduction
inline at expression arms; candidates pass the complete Pair/Choice to
aggregate_relay -> aggregate_leaf -> score_value inside those same pure roots.

Each relay passes the SAME parameter to leaf twice and adds both scalar results.
Leaf saves its incoming parameter, overwrites the parameter with Pair(9,2) or
Short(9), dynamically guards Tiny(trip), then reduces the SAVED value. The named
reduction uses an ordinary statement match and keeps exact payload nominal types.
Root saves original Pair(2,9)/Have(Pair(2,9)), overwrites original, calls the selected
relay, observes its saved caller value unchanged, then overwrites that saved local
and observes both independent values. This makes repeated actuals, parameter
reassignment, caller preservation and local snapshots contribute to the score.
No cost/performance gain is measured.

Eight rows per shape (16 total): plain gate0/1 success, unselected invalid right/
left work, keep selected left/right guard traps, keep gate0 snapshot success and
keep ordinary B-finalizer refusal (BErr4 then AErr3, keep Err4). All normal paths
physically openA1/openB2 then closeB/closeA once; no C/D opens, no owner live.
Selected traps use raw BErr64/AOk1 cleanup (payloads invalid under Code/Done),
return outer false and preserve output words. Each finalization vector is[1,1,0,0].

Record values: input reduction29, selected reduction58 or146 (29/73 twice),
unchanged caller29, later saved37, independent original92 => Ok216 / Ok304.
Named values: same selected58/146 and caller29, saved Short3 contributes33,
original Short9 contributes93 => Ok213 / Ok301. Unselected invalid work retains
those answers; selected invalid work traps. Finalizer refusal publishes [1,4].
These are independently written constants, not target output. All four control/
candidate bodies are complete; actual baseline must validate controls first.

## Conditional exact S030 adoption

ADOPTION-PROPOSAL.json preserves the exact old S030 record-argument refusal row
and conditionally proposes only that row's current admission after actual checks.
Its copy_pair parameter is explicitly Pair with default .value; result is the
same closed Pair, body is ordinary return with no Exprmatch, no effects/provider
or owner. It therefore fits this future contract. No other old row is adopted;
effect/task lexical refusal, wrong nominal and aggregate-caller-own-Exprmatch
remain intact. Preserve original bytes, S_UNSUPPORTED and first receipts.

Before this extension, controls should admit and candidates refuse at the scalar-
parameter callee purity gate. Future authority checks should separately assert
that valueAllowed Some with parameterAllowed NONE STILL refuses these same real
aggregate-parameter helpers. Count/scope/loop caller permissions are not changed.
Root owns review/freeze/baseline, later implementation and actual qualification.
