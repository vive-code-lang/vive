# Composing resource obligations

This plan now has qualified three-cause values and a bounded two-owner
implementation. The modeled-trap contract remains unchanged. Read
[the resource coverage](../../RESOURCES.md), including SSH, before generalizing
this synchronous profile to other resource families.

The next [policy and edit-context experiments](scope-and-context.md) first
compose existing bounded failure scopes with count workers, then investigate
explicit ordinary-exit mappers and revision-bound custody facts. Their separate
gates preserve the qualified ordinary-cause and trap distinctions below.

There are two separate problems: retaining every ordinary failure, and generating
cleanup from the owners actually live on an edge. A wider result does not solve
custody. A cleanup stack does not make several error payloads representable.

## Preserve ordinary causes first

Freeze a value-only composition with one operation and two finalization Results.
All eight success/refusal combinations must preserve the selected failure codes,
including zero. The three-failure alternative needs three independent scalar
fields. The original two-field named-outcome profile could not express that report
without losing a cause, packing unrelated nominal domains into an integer, or
introducing a second unsupported feature such as nested outcomes.

The implemented value slice admits a third scalar field in **copyable** closed
outcomes, using the existing tag/payload transport. Three is a development support
envelope sized to this concrete task, not a production language arity limit.
General records/nesting and a wider profile remain separate decisions. Preserve
the owned-outcome limit of one owner plus at most one scalar on each ordinary
exit; their binding/lowering currently selects a single scalar field. Merely
relaxing the parser would risk silently losing additional owned payloads.

Freeze construction, all eight result combinations, zero codes, repeated local
copies, private parameter mutation, source-order inference, inactive-word zeroing,
wrong nominal field order and traps in the third payload. Run both call strategies
through actual Core/reference/native execution and detect an admitted field-swap
mutation. Retain the original two-field sources and observations; record the
specific previous three-field refusal as an intentional promotion. This is new
expressiveness, not an efficiency result or multi-owner support.

## Generate cleanup from live obligations

Do not remove the existing one-owner guard in isolation. A private admission-only
probe removed just that gate: `open A; open B; close A; checked conversion; close B`
produced a Core ownership-join rejection, while the reversed close order admitted.
The current nested labels assume the enclosing owner remains live. This was a
mutation experiment using the c9fa666 tools, not resource execution or a product
change; Core admission caught the invalid lowering.

The qualified ownership corpus distinguishes ordinary finalization from modeled
trap unwinding. Start with two independent synchronous owners, explicit ordinary
finalization and reverse-acquisition cleanup of the owners still live at a trap.
Do not infer independence for borrowed/anchored owners, cancellation, asynchronous
work, or effects at a provider. Decide the admitted ordinary close orders from
actual fixtures before changing the checker.

The implemented bounded profile requires LIFO consumption and follows continuing
cleanup state at joins. A future general close-order continuation scheme must include owner slot, identity, order and surrounding continuation in
its key; equal owner counts are not enough. It must handle acquisition refusal,
consumption on both exits, retained-error transitions, helper traps, branch joins
and zero-iteration loops. Continue rejecting unsupported transfers rather than
letting the renderer guess custody.

## Review and falsification

A code-free Claude Opus 5.5 max-effort consultation recommended a two-owner LIFO
profile first and challenged widening to four fields without an encoding. The
three-cause fixture above gives the width a concrete reason while keeping it
separate from ownership. The review did not inspect source or execute tests.

Its proposed trap report and continuation after arbitrary finalizer faults are
outside today's contract: modeled Surface traps publish no ordinary payload and
Core/native faults retain their distinct behavior. Do not silently add those
promises or alter frozen single-owner observations to fit them. Ordinary
operation/finalization Results must preserve all causes; that does not establish
exception safety for arbitrary foreign failures.

Required ownership controls include outer-first consumption followed by a trap,
inner-first consumption followed by a trap, a refused second acquisition, failed
explicit finalization, a helper trap with another owner live, and a failure in
generated finalization. Verify exact finalization order/count and retained causes
against an independent event oracle, then check every generated Core program.

Measure full declarations, composition helpers, diagnostic repairs and provider
setup. Do not compare newly expressible behavior to a weaker baseline. Larger
payloads and expanded owner support do not themselves satisfy the minimum 2x
whole-agent target; compact scope syntax comes only after these behavior gates.
