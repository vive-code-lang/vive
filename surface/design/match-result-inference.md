# Candidate: infer an exact match result from an existing arm type

Source-only proposal; no implementation, permission, target run or specification
change. Keep S020/S021 qualification and publication separate.

## Outcome

Removing an explicit local match-result annotation is feasible when an arm
already supplies one unique exact ground type. Reuse the existing contextual
checking path after choosing that type; do not infer a new nominal domain from
literal values, layout, later statements or numeric ranges. Literal-only matches
must still fail S_INFERENCE, including the frozen old unanchored-literals row.
Public/helper signatures, modes, policies and native admission stay unchanged.
This is a small authoring improvement, not a demonstrated whole-agent gain.

## Actual implementation seams

- Elaboration/Statements.lean:52-56 passes `none` for an unannotated binding,
  then requires bindability and binds the result. Returns, assignments and
  annotated bindings already supply a contextual solver variable.
- Elaboration/Expressions.lean:249-255 deliberately gives a bare numeric literal
  a fresh unresolved cell without context. A boolean has fixed Bool; a name
  uses its existing local cell. Record/domain constructors at170-201 and ordinary
  calls at225-244 already produce exact declared result types.
- The match case around Expressions.lean:298-345 currently requires `expected`
  and calls `known` **before** checking the scrutinee/arms. This is the unnecessary
  gate for `picked := match ... { ... => typed_record; ... => Pair(...); };`.
- Solver.lean:97-143 has bounded union-find cells: `fresh`, `typeOf`, exact
  `combine`, `unify`, and `known`. Ground types never change and same-width
  distinct nominal types cannot unify. Bare numbers do not choose a type.
- Expressions.expression at48-76 unifies an expression with its expected cell;
  it does not require the cell to be known in every expression form. Thus a
  fresh match-result cell can collect ground evidence from simple arm values.
- `stored` at Solver.lean:155 records a site, not a type or a default. Numeric
  constraints/defaults and constant checking happen separately; they must not
  be used to invent a match result after the local boundary.

## Why “fresh result, check all arms, then known” needs care

For simple literals/names/record constructors/typed helper calls, checking each
arm against one fresh result cell will unify an exact type when a typed arm is
visited. Literal-only arms leave it unresolved and still refuse. That is a good
mechanism, but not a sufficient first contract by itself.

Nested context-sensitive expressions can make it arm-order dependent. Example:

    picked := match probe() {
      Ok(_) => match another() { Ok(_) => 2; Err(_) => 3; };
      Err(_) => a_typed_N;
    };

If the nested match insists on `known` before the later outer arm anchors N,
this order refuses. Reversing outer arms may admit because N is already known.
A bare contextual constructor such as Ok(...) has the same problem, although
outcome-valued results remain outside current S021. A late shared numeric cell
or generic call also must not silently pull a nominal type from later statements.
Do not adopt a rule whose success changes just because exhaustive arms reorder.

## Recommended bounded first rule

Prefer a cheap **ground-arm anchor scan**, then ordinary full checking once.
Only use exact independently available arm type evidence:

1. A direct arm local whose existing cell is ground, including an exact payload
   local in that arm's scrutinee-derived scope.
2. A declared record constructor or explicit domain conversion at the arm root.
3. A direct monomorphic helper with an explicit ground result signature.
4. Optionally fixed Bool literals; this is a defined type, not domain guessing.

Keep arbitrary arithmetic, unresolved private parameters, generic/deferred calls,
unanchored nested matches and contextual bare outcome tags out of the anchor
set initially. Such expressions can still be checked after some other arm
supplies the exact type. Later extensions need their own independent controls.

Check the scrutinee to obtain its exact alternatives, then build each arm's
small temporary anchor lookup with payload names shadowing outer locals. Avoid
retyping an arm expression or installing speculative calls/template requests:
read existing ground cell/signature/declaration data and ordinary name
resolution. A side-effecting helper's declared result may be an anchor, but
this grants no new effect/purity permission and executes nothing at compile time.

Collect all eligible anchor types. Require exactly one nominal identity; two
different identities must refuse with S_TYPE at an original conflicting arm,
not pick the first or widen a domain. If there are no anchors, keep S_INFERENCE
at the match keyword. Once selected, call the existing arm checker with a
fresh cell of that exact type. All current shape/copyability, arm/tag/arity,
nominality, static constant, scope, purity/profile and budget checks still run.
The explicit-context path should stay exactly as it is today.

This makes arm order irrelevant without a second inference solver or recursive
speculation. A nested literal match can receive the outer ground context before
being checked, while a standalone literal-only match remains ambiguous. If that
extra nested permission is not desired initially, reject inferred-anchor forms
with context-sensitive nested arms symmetrically in both orders; do not leave
that outcome accidental.

## Minimal frozen controls before implementation

Use current admitted explicitly annotated programs as controls and remove only
the selected local annotation in candidates. Keep runtime recipes small.

- Record local/constructor: asymmetric Pair(2,9)/Pair(7,3), including nested
  record shape. Both arm orders must infer the same exact Pair and preserve
  existing full-lane/snapshot behavior and scalar wrapper API.
- Typed helper: explicit Pair-returning helper in one arm, a Pair local or
  constructor in the other. Check unused helper bodies and original call/effect
  admission; inference must not skip validation of an unselected arm.
- Scalar anchor: a typed N local or explicit N(2) in one arm and a valid literal
  in the other. Both orders admit; literal-only2/3 still refuses S_INFERENCE.
- Payload anchor: Result[N,N] binding value/error to the result, and a same-layout
  Result[N,Other] case which refuses S_TYPE unless explicitly converted.
- Static bad literal in an unselected arm still refuses S_CONSTANT after an
  exact anchor is found. Arm payload escape still refuses S_NAME.
- Nested literal match versus typed outer anchor in both orders: select and
  freeze the intended disposition explicitly, rather than relying on traversal.
- A forward later use/assignment must not provide the missing anchor. An
  unresolved/generic arm alone and bare outcome constructors must not manufacture
  one. Preserve raw/unchecked, resource certificate, outcome-result and native
  record ABI restrictions; inference changes source annotation, not authority.

Actual validation should compare selected API, Source mappings and emitted Core
admission, then replay the same independent scalar/native record recipes. This
is not a reason to repeat large earlier campaigns or claim token/performance
wins. Keep all old unanchored and conflicting-nominal failures unchanged.

## Compiler budget

One linear anchor scan over arms plus one existing full expression pass is
sufficient. Use the existing64semantic-depth/48parser-depth, branch/node and
layout budgets; do not add global fixpoint search, repeated speculative passes,
cloning or body-based overload resolution. Ground type lookup is bounded by
existing environment/union-find operations. Charge any new anchor walk in normal
compiler accounting and preserve the fast explicit-context path.

Suggested later subject: feat(surface): infer exact match results from typed arms
