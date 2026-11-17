# Private domain-generic helper — bounded feasibility intake

The bounded mechanism is implemented under #451 and is being qualified. Read the
[selected contract](../tests/inference/private-numeric-generics/DECISIONS.md) and
[current state](../STATE.md) before treating the feasibility notes below as status.
The selected instance limit is64 per checked graph, rather than the earlier
per-module proposal. Runtime, editor/package and cost gates remain separate.
One NumericDomain binder, arbitrary bounded arity of explicitly T-typed value
parameters, explicit T result and ordinary pure scalar body is a useful first
mechanism. `max[T](a:T,b:T)->T` denotes the idea only; this note chooses no new
spelling, tool protocol or spec edition. Calls infer a CLOSED nominal T; they do
not change the existing meaning of unmarked private monomorphic helpers.

## Existing mechanisms and actual gap

Not already scalar-0: Declarations.lean253 explicitly rejects generic `[... ]`;
FunctionDecl44–50 has no type binders; TypeRef in Syntax.lean27–35 has only closed
named/host/Result references. Elaboration.lean77–88 creates ONE solver signature
per function name, sharing private parameter cells across calls. Its current
conflicting nominal calls must continue to reject. That is #434 monomorphic
inference, not a generic instance mechanism.

Already present, and separate: Core physical/logical procedures, Frame type
substitution/families and ordinary checked generic instances; Provider.lean7–20
selects explicit Core arguments, requires all `.word`, and preserves their checked
frames. This is not a Count/Byte Source domain abstraction. Do not recreate that
word-instance/R3 path or textual Frame-family expansion. PLAN20–30/142–151 retains
#434's narrower contract; S4 at438 explicitly plans bounded generics/inference.
SF-026 preserves semantic code-sharing requirements; SF-007's owning generic
wrappers remain outside this scalar slice.

## Minimal mechanism, not a max-only exception

Use one explicitly scoped template binder with NumericDomain kind. Bool is not a
NumericDomain despite being scalar. Resources, records, views, hosts, ownership,
providers/framed/forwarding templates, generic public boundaries, effectful generic
bodies and generic recursion stay outside. Existing admitted signed-domain
restrictions still apply to each closed instance; this note grants no new signed
profile. A body cannot gain purity just because its current effects array is empty:
foreign/provider/host/task reachability must remain excluded. Effectful CALL
ARGUMENTS still evaluate under their existing caller contract and order.

Keep instantiated `Ty` closed. Add scoped binders/type-reference substitution to
template AST; never register T as a fake numeric domain or erase it to raw word.
Resolve qualifies free names in the defining module but preserves binder identity.
Normal signatures and public closure remain concrete. Each template call receives
fresh existing solver variables for its T, unified with actuals and result context;
requiring NumericDomain reuses the existing numeric constraint/known operations.
Do not reuse the current single global T cell or specialize by first call order.
Mixed Count/Byte actuals conflict unless the caller explicitly converts them.
`max(0,0)` needs a determined result/argument context, otherwise it refuses.

After ordinary constraints settle, intern a closed instance keyed by DEFINING
module/declaration identity and exact canonical nominal argument tuple. Equal
bounds do not merge distinct nominal keys. Repeated same-key calls reuse one
checked instance, but every authored call occurrence remains. Use hygienic private
symbols and retain template origin, binder substitution, body sites and requesting
call sites; generated instances never count as additional authored Source.
Substitute the AST once per distinct key, then use existing ordinary elaboration,
constant/range checking, effects, call validation and lowering. Check ALL requested
instances: one successful Byte instance cannot mask an invalid Count instance.
This is checked closed instantiation, not a theorem that every possible future
NumericDomain satisfies the body. An unused/unresolved template needs an explicit
initial policy; refusal is safer than silently retaining an unchecked body.

A finite worklist can support ordinary acyclic template composition without a
per-leaf allowlist. Reject source cycles before growing new instances and retain
ordinary call depth. Proposed review limits: at most16 closed tuples/template and
64 generated instances/module, plus a charged aggregate cloned-AST budget. These
numbers are proposals, not measured optima or adopted defaults. Existing emitted
expansion128/frame256/instructions8192 (CallPlan17–20) and call depth12
(Elaboration153–176) still apply; duplicate call occurrences are not deduplicated
when charging expansion (CallPlan24–32,41–56). Budget both unused requests and
failed work; don't discover an unbounded graph before checking a cap.

## Required paths and genuine frontend work

- Declarations/Syntax/SyntaxJson: explicit binder AST and parsed origins; preserve
  old declarations/JSON and complete body edit spans. No general kind/generic DSL.
- Resolve/Environment/Elaboration.Solver/Expressions: template registry separate
  from concrete signatures, fresh per-call T constraints, delayed closed target
  selection and canonical pending-call resolution. Current callExpr looks up one
  ground signature and returns its ground result (Expressions159–208); this is the
  principal missing mechanism, not a one-line parser change.
- Elaboration/Types/Pipeline: bounded instance planning BEFORE concrete body checking,
  ordinary checked clones and an explicit origin map. Keep existing Ty/FunctionType
  closed downstream; do not rewrite source text or lose original token errors.
- CallPlan/Lowering.Layout/Calls/Body: feed resolved private clone targets to the
  incumbent inline/shared machinery. Per-instance domain guards and constant
  failures must remain exact; audit all target lookup sites, not a new backend.
- Authoring.Context/Driver.Interface: retain one authored template body and show
  its relevant closed substitutions/call origins distinctly. API stays only the
  unchanged concrete public entries; private generated names don't leak as APIs.
  Existing normal context currently assumes one CheckedFunction/name.
- Edit/freshness: edit the original body once, validate every demanded instance
  before publishing and invalidate graph revision. Existing edit.py154–175 uses
  source graph revision plus complete-body check; preserve that transaction.
- Package.Sources83ff/182–217 and Compiler.Package cache/admission: use the SAME
  instance pass for parsed scalar Source, NOT the Frame.isModule route at74–82.
  Private templates remain private to their defining unit. Cache all template
  bodies AND call-context/closed-tuple dependencies. An unchanged header with a
  changed caller domain must not reuse an old clone; body-only edits invalidate
  all instances. Cold/warm/stale/restore checks are required before package credit.

This is frontend work across related paths, not a tiny Signatures patch. Freeze
inference/instance/origin contracts first; do standalone pure max + explicit
ordinary controls, then qualify context/edit/package consumers of that same pass.
Do not announce complete package support from standalone success.

## Backend and sharing answer

No new Core instruction/ABI is needed: closed scalar clones lower to existing
word procedures using current guarded input/results and private calls. Shared
mode can share repeated calls to ONE closed instance. Count and Byte may still
need different wrappers/guards; equal word layout is insufficient to merge them.
Core's Shape experiment is not an automatic production Surface sharing policy
(FEATURES SF-026). Initially emit ordinary workers per closed tuple and let the
existing modes run. Cross-instance factoring is a later independently justified
optimization, not a prerequisite or an implied size gain.

Fair controls: (A) two authored concrete max helpers; (B) the existing explicitly
selected Core word max with exact Source-domain wrappers; (C) one new template
with two closed instances. Match public APIs, guards, evaluation order, repeated
call counts and both emitted modes. Report authored source, generated Core,
checked bodies, cold/incremental CPU/RSS and native outputs separately; neither
one source body nor two clone symbols proves a token/speed/size win.

## Independent small future packet (not authored or run here)

| Group | Literal expectation/control |
|---|---|
| Two domains | Count0..2 max(0,2)=>2; Byte0..255 max(17,255)=>255; equal inputs33=>33 in Byte. Concrete helpers and Core word control agree. |
| Exact nominal identity | Other0..2 is a separate instance from Count. Mixed Count/Other actuals refuse; explicit Count(other) may establish the chosen instance. |
| Kind/shape failure | Bool/resources/records/host/view T refuse even if physical shape is one word. Public template/provider/borrow/edit modes remain excluded. |
| Unresolved/conflicting T | Untyped max(0,0) refuses without context; a Byte result context selects Byte. One call with Count and Byte refuses; both separately typed calls to unmarked monomorphic max still refuse as before. |
| Per-instance body checking | A selected Count and Byte instance cannot share one unchecked body. A literal255-returning numeric template may fit Byte but fail Count: save the actual per-instance failure at authored origin, no first-call-order dependence. |
| Eager order/single evaluation | Controlled left/right scalar callbacks returning17/33 must log left,right once PER authored call. A later argument trap keeps earlier work, omits the callee; repeat twice gives four callback events, not one memoized result. |
| Arithmetic bounds | An opted-in bump T retains Count2+1 trap and Byte255+1 trap; full-word MAX+1 traps carry. Earlier intermediate failure survives a later multiply0/conversion; no raw-word erasure. |
| Budgets/provenance/freshness | Same tuple repeatedN calls=>one checked clone but N call sites; two exact tuples=>two instances even equal bounds. Chosen caps admit at limit/refuse next; recursion refuses. Body/caller-type edits invalidate all affected instances while public API stays concrete. |

All are independent forecasts needing frozen Source/control literals before
implementation. No target, build, tracked write, source/HEAD/index change or new
runtime/ABI claim occurred in this intake. Surface-specific candidate belongs in
surface/design/private-domain-generics.md if adopted; complete agent/cost studies
belong in docs/research only when measured. Coordinate Core boundaries with Jeff
and retain SF-026/R3 controls. Future implementation subject must be Conventional,
e.g. `feat(surface): infer closed private numeric helper instances`.
