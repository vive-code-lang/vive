# Opt-in authored-origin tracing — source-only design review

Shahzad/OriginContract, 2026-11-07. Reviewed the current Graph, scope/pattern
normalization, authored index and custody collector against this private packet.
This is a prospective internal API recommendation, not an implementation or a
production profile freeze. No compiler/index/collector/query/test/build ran;
the packet, shared source and Root's ab9ed qualification HOLD are unchanged.

## Smallest clear API

Prefer one keyword, provisionally `trace_authored_origins: bool = False`, on
`modules.load`, `Graph`, `failure_scopes.probe` and `check_parsed`. Require an
actual bool. Keep it independent of `SourceProfile` and the experimental scope
flags: it requests internal correspondence metadata, not another admission
policy. Preserve Graph's current CONTROL versus READONLY_BYTES decisions.

Prefer a separate internal consumer, provisionally
`index_scope_origins(source, checked, *, source_name)`. It requires the complete
compiler-produced trace for this one closed pilot. `index_authored` stays the
ordinary API and still refuses marked graphs as ambiguous-origin, including
wrapper selection and even when tracing was enabled. Missing/unavailable trace
must refuse the new consumer; never silently reparse and guess correspondence.

A closed enum/profile keyword could become useful when independently qualified
origin profiles actually differ. With one pilot it adds a second selector and
risks confusing Source admission with origin availability. A new tracing load
function would duplicate Graph option forwarding; the bool plus separate index
function is smaller. These names are design candidates, not new public CLI or
captured-request options.

When False, do not import/build an origin ledger, clone or walk syntax for it,
allocate per-node origin maps, change budgets, or route an ordinary branch
through a different checker. The flag cannot authorize supplied callbacks or
sidecars. A private compiler-created builder may be passed between transformation
helpers, but no caller-provided ledger may be accepted by load/probe/check_parsed.

## Concrete pipeline conditions

1. `modules.py:216` calls `probe(entry.text, ..., source_name=entry.path.name)`
   after Graph's first parse. Capture from **that actual parse**, before marker
   expansion/private preparation, not Graph's earlier Node identities. Parser
   currently writes the label to tokens, without retaining a separate
   `source_name` field (`parser.py:38-47`). Retain the actual parse label in the
   compiler-created parse descriptor; do not recover it from a convenient token
   or normalize basenames. Direct check_parsed with no such descriptor can
   finish ordinary checking but cannot manufacture a source-label association.
2. Initial trace eligibility is availability bookkeeping only. An unsupported
   origin shape must still take its existing ordinary Source path and produce
   its original diagnostic. After successful normal checking, the opt-in result
   can carry immutable complete-trace or unavailable(reason) metadata. It must
   not turn successful Source into a new S_* failure, mask an existing failure,
   broaden imports/targets/loops, or expose partial facts. Do not reroute the
   other Graph branches merely to attach a trace. A failed internal invariant
   supplies no origin result; do not disguise unrelated exceptions as success.
3. `raw_clone` copies syntax and constructor metadata only; `clean` and the
   suffix rebuild create fresh Nodes. An arbitrary `node.origin` attribute is
   insufficient. Transfers are needed at raw helper snapshots, pattern fallback
   cloning, marker matches/arms, owner renaming, all clean copies (also wrappers),
   and the iterative selected-tail/propagation reconstruction. Capture original
   authored spans before fresh token text changes their apparent length.
4. Resolve declaration slots against the fresh final `Checked`, only after its
   normal custody succeeds (`failure_scopes.py:429-435`). The prepared model,
   planner `failure_site` and prospective cleanup acknowledgements are not final
   authority. Retain no prepared Binding/Type/Function in the completed ledger.
   Graph's later unchanged check still runs; this internal source-text ledger
   is not a source/provider/compiler freshness seal.

The closed pilot remains the packet's standalone private Reader/scalar-Result
shape, covering the whole unit, including bodyless prototype parameters and
ordinary wrapper declarations. Other successful Source shapes remain ordinary
programs with unavailable origins. Their unsupported-profile refusals cannot
count as stale-detection or transfer-positive controls.

## Closed roles and bounded accounting

Use a finite role vocabulary and explicit clone lineage, with one primary
authored/synthetic classification per final object. The acquisition match is
the authored using entry; the selected-pattern match is its authored before-RHS
entry. A mismatch Err return maps to the carry initializer **before** its error
expression. That initializer's generated carry Binding is synthetic, despite
the Node's authored event association. Acquired h and selected v resolve to
their exact final payload Bindings. An authored statement's contributing
expression child-path is distinct from its selectable statement-entry identity.

Enumerate acquisition-refusal, discard, propagation-routing, cleanup/caught,
replace-assignment and propagated-return objects explicitly. Check their
function/parent/clone associations, not role strings alone. Unknown, lost,
duplicate or cross-function mappings refuse the origin consumer with no partial
facts. A moved continuation must have one consumer. An ambiguous multi-clone
fallback must not select its first copy. Generated nodes reusing an authored
token do not become new authored sites; a genuine authored tuple still selects
its one event, not an imagined requested cleanup edge.

Keep ledger size bounded by the existing raw/final syntax and declaration
inventories; do not retain an AST-sized copy per site or an unbounded rewrite
history. Preserve the existing cumulative raw-before-clone, parser/pattern and
final8192 limits, and collector binding32/walk8192 limits. Trace-budget refusal
is internal availability, not an alternate language cap. Exact before/after
facts remain the packet's manual oracle, with no-loop null distinct from A09's
empty loop requirements.

## Snapshot and spelling risks that need explicit fixes

`authored_sites._checked_snapshot` currently omits `single_owner_functions`,
although every ownership recheck reads it. Add that field to the checked-model
snapshot. Also protect index source_name, ordered function/binding/statement
tables, declaration display names/spans/modes, visible-name pairs and finalized
ledger contents/associations. Current `require_current` protects only Checked;
replacing an index tuple or label alone would otherwise escape that comparison.

Keep one shared checked-model snapshot per index. Freeze index/ledger primitive
fields separately, retaining shallow `_ObjectRef` associations to final
Functions/Nodes/Bindings. Do not recursively freeze each row's referenced whole
Function AST or serialize object addresses. Require-current must compare both
snapshots before and after the complete normal observer walk.

`binding_ref` and `custody_facts` currently use final `binding.name`; renamed h
therefore needs one verified authored-spelling accessor used by both display
and shadow lookup. The visible table must map authored spellings to exact final
Bindings. Do not inject generated aliases, use final binding-list offsets as
authored ordinals, or make v visible before its RHS/in the mismatch fallback.
The packet's nested scalar h must shadow lookup without replacing the live
owner duty. Ordinary typing/custody continue using the final Binding identity.

## First small implementation slice after Root freezes the contract

Implement only the opt-in standalone producer, explicit transfer accounting,
separate internal index and verified authored-name access. Keep every public
context/editor/captured installation path unchanged and unavailable as today.
Use the exact before/after pair, replace and shadow neighbors plus the already
manual stale/role/refusal controls; do not add another language feature.

The first tests should establish tracing-off never constructs the builder;
on/off give identical ordinary diagnostics, APIs and both emitted styles;
final normal custody and all existing budgets still decide admission; and the
default index still refuses even a traced marked unit. Include an ordinarily
invalid outside-pilot source to test diagnostic precedence, and an ordinarily
valid outside-pilot source to test unavailable origins without lost admission.
Then require all29 full manual facts and ledger/index/single-owner mutation,
clone-loss, generated-edge and late-walk failure controls. These are prospective
controls, not claimed passes. Root separately selects actual Core/map/C product
correspondence before reusing historical runtime evidence.

Accurate source fallback/close origins could support the packet's later
conditional recovery repair without confusing synthetic cleanup or a scalar
shadow with the owner. Site collection alone is not that task, edit authority
or a saving. Charge schemas, full dependencies/receipts, retrieval, verification,
failures and repairs against equally focused/factored Core. Existing E05
successes and negative2x result remain unchanged. No implementation authorized
here; later promotion requires a cohesive Conventional Commit.
