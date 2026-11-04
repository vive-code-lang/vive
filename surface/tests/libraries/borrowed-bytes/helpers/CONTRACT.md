# Call-local windows in Source helpers

Candidate for [#302](https://github.com/vive-code-lang/vive/issues/302), frozen
before changing checking or lowering. Current normal Source refuses these
helper arguments. This document grants no new admission or host authority.

Reuse `input[first..last]` at a Source helper's existing read-only `Bytes`
parameter. Its endpoints are half-open positions relative to the helper's
incoming view, never offset/count. Preserve contextual literals and ordinary
nonliteral inference/guards. Snapshot first, then last, check the window, then
evaluate later arguments. Ordinary outcomes, domain traps and before-entry
failure remain distinct. Ignoring a result cannot skip its payload guard.

The helper observes exactly that call-local view. Nested windows are relative
to their immediate parent; returning from a nested call restores the parent.
Views remain read-only, synchronous and nonescaping. No view local, byte return,
mutable/root alias, additional root, resource or generic profile is admitted.
Raw/internal controls remain closed. Existing historical helper-window
refusals require an explicit normal-profile supersession when adopted.

Both `inline` and `shared` routes must emit actually admitted Core and match
the same independent outcomes. Current inline body substitution cannot replace
a Core call-window frame. Reuse existing checked procedures or another admitted
representation; do not introduce unsupported window operands in ordinary byte
instructions. A physical sharing choice is separate from Source admission.

`cases.json` contains literal Source examples, baseline/candidate admission and
independent expected output words. `provider.vive` reads a byte or a view length;
expected values are authored from the input, not compiler output. The separate
`ordering.json` ports seven previously frozen effect histories through a Source
helper. Its original values/traces are retained, not called new blinded holdouts.
Provider entry, endpoint effects and later arguments must preserve that order.

Before implementation: qualify current refusals and whole-root controls with
fresh Core declarations, then author manual Core/window controls and freeze
admitted translation mutations. Before adoption: review both specs and
S-LIBRARY-003, execute real Source→Core→Reference/native observations, normal
tools/body editors, stale/invalid revisions and refused artifact absence.
An invalid Core mutation does not count as a behavioral counterexample.

This is an additive source capability candidate, not a token/performance win,
production syntax freeze, general borrow system or native-refinement theorem.

Execution note: the Source values/order and review additions were frozen before
the local checker/lowering prototype. The manual Core and mutation plans in
`runtime-controls.json` were authored afterward, before runtime qualification.
They are informed post-prototype controls, not part of the original baseline or
blinded evidence. This sequencing differs from the initial manual-control plan
above; it changes no earlier literal oracle. Keep those provenance groups explicit.
