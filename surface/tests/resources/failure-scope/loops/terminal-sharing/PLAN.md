# Share an identical terminal tail

**Frozen protocol; private runtime/text-size gates pass.** The [size screen](../COSTS.md) found
16–32 extra O2 text bytes in the four main loop entries. Preserve the qualified
original expansion and its complete observations while testing this narrower
control-flow rewrite. Do not change normal loop admission or paired contract78.

## Rule to test

Consider a loop immediately followed by its block's final two statements:
bind the selected consuming finalizer's scalar `?` result, then return a
copyable outcome. A branch inside that loop can end with the same two
statements. If their fully typed expressions agree, replace that inner pair
with `break`. Execution reaches the identical outer tail without evaluating
the loop condition again.

Compare resolved calls, constructors, types and **binding identity**, not
identifier spelling. An unused result binder may differ; a returned local must
still refer to the same binding. The finalizer must consume the same marked
owner. Do not descend into a nested loop when redirecting an outer loop's exit.
Preserve original `break`/`continue` behavior and every earlier statement.

This does not move a conversion before close, outline a helper, introduce a
closure or erase a guard. It adds no function, slot or language feature. Retain
both original and shared-tail spans in an explicit origin-merge record, then
repeat the complete ordinary type/custody check. Keep it opt-in behind the
standalone internal loop probe; default emission stays unchanged.

## Independent gates

The [new literal cases](cases.json) precede implementation. A failing narrowing
after close must be skipped when close returns ordinary error zero. Shadowed
`total` bindings must not merge. The [nested-loop source](nested.vive.in) must
return zero: incorrectly redirecting its inner return changes the value to one
with the same physical cleanup.

Repeat the original twenty histories, four malformed-error holdouts, admitted
wrong-break control and these five cases through actual Core, scripted Reference
and physical native O0/O2/fatal sanitizers under both policies and emitters.
Keep source budgets, nominal identity, private access, exact errors, all custody
edges and span information. Missing guards, reordered effects or changed native
outcomes fail the experiment even if code shrinks.

Measure every one of the eight native size rows at matched flags. Require the
main regressions to disappear without losing the earlier entries' behavior or
size; retain losses and keep the flag private if it does not earn adoption.
Whole-agent tokens, useful-execution time and complete deployment remain separate.

## Implementation checkpoint

Internal `probe(..., experimental_loops=True, terminal_sharing=True)` now tests
this rewrite. Defaults and the normal module loader remain unchanged. The
implementation runs after the private typed/custody analysis and before ordinary
expansion/rechecking. It records exact original/shared statement spans in
`failure_scope_report.terminal_sharing.origins`. Thirteen focused checks pass,
including all three frozen source shapes and unused/result-used close binders;
actual independent runtime and eight-row size qualification are now recorded
in the [qualification guide](README.md) and [size inventory](SIZES.md).
Core VC-003, VC-008 and VC-013 meaning, guards, custody and ABI are unchanged;
neither paired specification needs a new source or host rule for this internal
semantics-preserving candidate. It is not admitted based on this source check.
