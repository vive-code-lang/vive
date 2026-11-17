# Owning results as ordinary call arguments

S-MODULE-021 implements this bounded Source mechanism after #442 and its editor
integration. The [paired rule](../spec/SPEC.md#s-module-021) states its limits;
[verified evidence](../../docs/research/results/nested-owning-call-arguments-linux-20261117.json)
records the finite qualification. The original intake inspected `e7be1a941` /
compiler `9d5c39fa4` without running a target; that chronology remains historical.

The useful case is an existing stored envelope passed directly to an ordinary
consumer: `finish(relay(report,Guard(0)),Guard(gate),post)`. The implemented profile
materializes only an already checked stored named owning result in an
existing explicit take position. Exact signatures, Source nominal identity,
provider mapping, public closure, finalizer origins and import authority remain
binding. No callee-name or leaf-body exception is needed. Existing callgraph
cycle/depth, scope and ownership limits still apply. Non-name opaque resource
actuals, constructors, split results, inferred contracts and borrowed inputs stay
outside this initial extension. Public direct-return eligibility is unchanged.

## Existing support and missing custody

[Syntax](../../core/Vive/Surface/Syntax.lean) already parses nested ordinary
calls. [Contextual elaboration](../../core/Vive/Surface/Elaboration/Expressions.lean)
checks the determined formal type, mode and call edges; its explicit-name check
applies to opaque resource actuals, not the stored-envelope case.

In [Ownership.Check](../../core/Vive/Surface/Ownership/Check.lean), `eval`
visits arguments left to right and then transfers take inputs. `takeNamed`
requires a named live duty. Evaluating a nested call consumes its inputs but
does not register an unnamed owning result. An explicit local binding currently
supplies that result duty through `applyBinding`. Relaxing `takeNamed` alone
would omit custody while later arguments execute.

[Ownership.Lower](../../core/Vive/Surface/Ownership/Lower.lean) similarly evaluates
arguments in order before `sourceCall` transfers them. Returned places are not
tracked until a named binding reaches `bindField`. `track` installs conditional
selected-owner cleanup; `removeDuty` and `transferArgs` remove it on transfer.
These mechanisms already support the explicit-binding control. Fresh typed
slots and checked expression sites exist, but this route has no general owning
argument normalization pass. No Core ABI change is indicated by this code read.

## Proposed checked temporary

Prefer a small per-call operand-materialization plan over rewriting authored
statements. Checker and lowering share a unique internal identity, exact type
and original expression site. Evaluate each argument exactly once in authored
left-to-right order. On successful return of a nested owning call, immediately
register its result as the innermost temporary duty, before evaluating the next
argument. A later trap cleans the selected owner once. Only after all arguments
complete does the outer invocation transfer the temporary to its existing take
formal and remove its caller cleanup. On an inner trap, no successful temporary
exists; the callee's existing cleanup remains responsible. If a physical owner
exists before a Source refinement check completes, its selected cleanup must
already be protected even though no Source-valid argument has been published.
Preserve the explicit-binding control's guard/cleanup boundary; establish the
registration/refinement order from code and independent cases, not held0 alone.

Preserve old-name and duplicate-take refusals. Internal identities must avoid
user bindings and SiteMap collisions, and diagnostics must retain the original
call/conversion origins. A represented cleanup refusal still consumes its input;
it must not turn a primary argument trap into successful scalar publication.
Do not blanket-track all call results: named bindings, matches and direct
returns already have their own custody paths. Do not hoist an owning call ahead
of preceding scalar effects or across short-circuit, branch or loop boundaries.
A broader AST normalization would additionally need to preserve statement heads,
lexical scopes, return-profile recognition and the same evaluation order; it is
not the default design here.

## Independent cases before implementation

Freeze literal outcomes and explicit-binding controls for six groups:

1. Normal nesting across all three selected WriteState alternatives, plus a
   second relay stage; compare exact scalar words and complete reused actors.
2. Inner guard trap: callee cleanup, no successful result temporary and no outer
   invocation or old-owner cleanup.
3. Successful inner return followed by a later scalar trap: selected temporary
   cleanup once, false/empty/held0 and retained native sentinel, including a
   consuming cleanup Err7 that does not replace the primary trap.
4. Earlier scalar trap and observable scalar effects on both sides of the
   owning argument: no skipped, reordered or repeated evaluation. Freeze an
   independent trace; terminal counts alone do not prove helper entry/order.
5. Malformed stored payload such as Code64: preserve the explicit-binding
   control's actual guard location. An opaque provider/relay result can be
   physically successful and require temporary custody before a later selected
   match validates Code. No eager materialization-time payload check is implied.
   Compare selected Uncertain cleanup, without old Dirty or double cleanup; see
   the [causal correction](../../docs/research/stored-payload-guard-correction.md).
6. Old-name reuse, duplicate take, wrong same-layout nominal, wrong mode and
   unsupported non-stored/split result refusals; preserve unchanged controls.
   Freeze semantic refusal first, not unobserved exact diagnostic precedence.

Reused actor stimuli remain reused histories. No novelty, token, performance,
whole-agent cost, native theorem or broad safety claim follows from this design.

Keep the [cross-layer value/use and call-transport review](../../docs/research/value-use-and-call-transport.md)
separate: this proposal changes neither the object model nor calling convention.

## Development implementation checkpoint

The development implementation carries checked per-call operand descriptors
through both module and selected-program lowering. Eligible nested Source calls
return the exact mapped stored nominal expected by an explicit take formal.
Each successful physical result receives temporary custody before the next
argument evaluates, then transfers at the outer invocation. This changes no
grammar, Core representation or native owning ABI. Shared and inline Core
admission and the independent actor/order gate pass at their recorded pins:
37 focused methods, 176 Reference and 352 native observations, including separate
exact native-order traces. These repeat ten writer contexts and four trace rows;
no whole-agent or native theorem follows. The old prebuilt baseline remains an
expected refusal, with its original secondary test errors retained separately.
