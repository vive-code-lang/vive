# Record-valued matches: bounded next candidate

Source-only feasibility note. No permission, compiler run, source fixture or
qualification is added by this proposal.

## Recommendation

The selected first experiment is a **closed record-valued word join** in ordinary
resource-free Surface graphs. Permit a known exact scalar or closed copyable
record result, and scalar or copyable-record outcome payloads. Outcome-valued
results remain a later experiment; the shared vector mechanism alone does not
authorize them. Preserve the current syntax, exact contextual nominal type, exhaustive
arms, arm scopes, once-only scrutinee, selected-arm evaluation and static checking
of all arms. This removes helper functions or mutable default-plus-assignment
wrappers around records and results without changing their existing transport.

Keep every graph with resource/owner/private-carrier metadata on the current
scalar-only certificate for this first successor. Do not implicitly widen
Ownership's pure site/result/caller closure. Host/view/task exclusions and
existing provider-bound/unsupported record-entry `S_ENTRY` remain. Export scalar wrappers for native qualification;
a new local compound value is not a new public native ABI.

Freeze the record-result and record-payload controls before implementing this
permission. If either reveals an unsupported invariant, preserve its refusal
and narrow the first experiment explicitly rather than widening eligibility.

## Why no new Core variant or ownership proof is needed

- `core/Vive/Surface/Layout.lean:40-58` already distinguishes copyable word lanes
  from nominal physical places. `recordBearing`/`carrierCount` use
  `Ownership.coreType?`; copyable records/outcomes have no physical owner carrier.
- `Types.lean:80-87` defines a record's recursive word width and a sum's tag plus
  maximum active payload width. Layout validation bounds layouts to 256 words,
  rejects cyclic/nonscalar record leaves and nested outcome payloads, and keeps
  exact canonical nominal declarations.
- `Aggregate.lean:18-29` already snapshots every bound payload field's lanes;
  `bindFields` works for record payloads. Statement matches use it today.
- `Aggregate.lean:62-85` already has simultaneous `assignWords` and canonical
  tagged construction with zero inactive padding. These are plain Core word
  places, not linear resource moves or runtime heap objects.
- `Lowering/Emit.lean:47-55,218-231` represents a composite `Value` with operand
  plus tail lanes and `.composite` kind. `Body.lean:120-131` already evaluates
  record/alternative constructors through Aggregate.

The important distinction is **checked copyable word layout**, not the spelling
`record`/`Result`. `Ownership/Model.lean:119-132` gives owning products/results
private physical carriers too. A broad `isRecord || isOutcome` test without
excluding those carriers would be unsound. Existing empty scalar records are
rejected by `Declarations.lean:114`, so this proposal need not invent zero-lane
Value semantics.

## Concrete implementation seam

1. `Elaboration/Expressions.lean:298-340` has two explicit scalar fences: result
   `isScalar` and every outcome payload `isScalar`. Replace them only in an
   ordinary resource-free context with a bounded checked-copyable-layout
   predicate. Require `Ownership.coreType?` absent, no owner/private-carrier
   authority, and existing validated record/outcome shape. Retain `expected` and
   exact unification, duplicate/missing-arm, arity and fresh nested scopes.
2. `Aggregate.matchValue` at `Aggregate.lean:121-162` currently allocates one
   result slot and moves only `selected.operand`. Allocate `types.width resultTy`
   fresh word slots, never initialize them with a fabricated valid/default
   value, and assign **all** selected operands through `assignWords`. Return
   `Value.ofOperands` with `kindOf`. Keep complete cleanup snapshots and bounds
   restoration; preserve scalar bounds metadata on the one-lane scalar path.
3. Check exact selected operand arity before zipping lanes. A truncated zip must
   not count as initialization. The actual Core checker must establish all join
   lanes initialized on every reachable successful arm.
4. **Do not merely reuse `guardResult` for composites.**
   `Lowering/Numeric.lean:29-42` guards numeric domains only and returns composite
   values unchanged. `Aggregate.guardValue` at `Aggregate.lean:34-50` already
   guards recursively, checks active tag/payload and zero inactive padding.
   Supply that whole-value guard for composite selected arms (for example via a
   Body callback) before any join-lane publication. Retain scalar `guardResult`
   for current scalar range optimization. Existing validated calls/constructors
   may already guarantee many lanes, but this is the correct explicit boundary.
5. Leave `Ownership/Check.lean:236-271,615-664` unchanged initially. Its scalar
   result/payload/caller/callee predicates deliberately protect resource graphs.
   Compound results in such graphs should continue to refuse until a separate
   typed-copyability certificate and custody corpus exist.

No new parser form, Core instruction, call ABI, register/memory distinction,
heap allocation, optimizer theorem or generic type solver is required by this
word-vector join. Actual compiler/target validation is still required.

## Small independent packet before implementation

Freeze matched helpers/statement controls and direct expression candidates.
Use private compound types and public **scalar** entry wrappers. Keep the
complete files and provider setup counted; no claim of a token ratio in advance.

A. Record result: private `Pair { left:Positive; right:Positive; }`, where
Positive=2..9 excludes zero. A scalar Result scrutinee selects Pair(2,9) or
Pair(7,3); a scalar wrapper returns 10*left+right (29 versus73). Add a mode that
reassigns an original record after selection, exposing accidental aliases.
No dummy Pair(0,0) is a legal control. A private helper with statement matches
and direct record returns is the fair no-default control.

B. Record payload: `Result[Pair,Code]` scrutinee; bind the Ok record and return
one record arm or a newly constructed fallback. Use asymmetric fields and a
nested-record variant to catch width/offset truncation. Rebind an outer record
with the same name only outside the arm to test exact scope and snapshots.

C. Later, separately gated copyable outcome result: a named outcome with an empty case and a two-word
record-bearing case, plus a scalar-error `Result[Pair,Code]` form if both share
the mechanism cleanly. Select different tag/width arms and inspect through a
scalar wrapper with distinct tag-dependent marker words. The narrower case's
inactive lanes must be zero. Active positive-domain fields must not be guarded
as inactive padding or initialized with zero. Preserve Err(0) as ordinary data.

D. Selected evaluation: one independently observed external word-only callback
in a selected record field; the unselected branch contains a dynamic guard trap
or different observable callback. Freeze success, selected trap and unselected
trap cases. Check once-only scrutinee and selected fields in order. Static
invalid constants in an unselected arm must still refuse compilation; runtime
unselected safety is not permission to skip static checking.

All actors use exact old admitted controls and current candidate refusals before
permission. Run Source/API/maps -> actual Core -> Reference/native at both call
modes/O0/O2. Export only current scalar wrappers, compare complete output and
unchanged trap sentinels, and retain the input-only model/physical observer
boundary. If native effect controls require a provider, freeze exact headers,
callback source and ordinary grant before build.

## Counterexamples and boundaries to retain

- Same-size distinct nominal records/outcomes must refuse; width equality is not
  type identity. Missing context must still request an annotation.
- Only copying the first lane passes one-field examples but fails asymmetric
  Pair and nested-record weighted observations.
- Partial join writes before a later selected field traps cannot publish a
  compound success. All exported output sentinels must stay unchanged on trap.
- Mutable default initialization can fabricate forbidden positive fields; use
  vacant vector results instead.
- Noncanonical inactive padding, wrong tag or malformed active field must fail
  at the correct boundary; zero inactive lanes are not positive-domain values.
- Payload locals cannot escape arms; record lanes must be snapshots rather than
  aliases of an outer local that is later assigned.
- Owned product/result/physical variant, resource-bearing graph, view/host/task,
  compound native entry and wider generic/public representation cases continue
  to refuse. Do not broaden them through a generic copyability test.

Potential benefit is fewer wrappers and duplicated branch assignments in real
agent code. No binary-size, compiler-speed, runtime-speed or minimum whole-agent
2x result follows from this source review. Those require complete-file/task
accounting and actual controlled measurements after correctness.

Suggested implementation subject:
`feat(surface): join closed record match values`

The owner has authorized ongoing Surface implementation. This note selects a
prospective experiment, not a passing compiler/native result. Follow the frozen
packet and actual old-gate baseline before changing admission.
