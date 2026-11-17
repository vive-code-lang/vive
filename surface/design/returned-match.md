# Explicit returned match statements

The selected bounded extension is `return match value { Tag(payload) => expr; ... };`.
The shared return marker is explicit. Arms and the complete statement each require
a semicolon. Only this statement form is selected; bindings, call arguments,
nested expression matches, arbitrary arm statements and implicit returns remain
outside it. Existing explicit return-arm/block matches remain available.

Normalize to existing match and return statements. Keep each derived return at
its own authored arrow site: custody tables keyed by source site must not merge
sibling arm states. Statement heads retain the actual arrow, while the outer
return head and match token keep their separate provenance. Arm expressions use
the same logical block depth, expression budget and lexical scope as ordinary
arms. Type, exhaustiveness, effects, custody and selected-only evaluation still
come from ordinary checking/lowering. No new owning shape, Core IR or ABI follows.

The independent packet is frozen at `b5137e231` under
[returned-match](../tests/returned-match/CONTRACT.md). Seven baseline commands with
tools `c702` meet their forecasts: control admission/API and emitted Core in both
modes pass; candidate refuses S_SYNTAX. Six literal histories cover selected
successes, unselected division/underflow, successful Err0 and selected traps.
The [qualification](../tests/returned-match/QUALIFIED.md) records the failed/fixed
builds, 65 focused methods and 76 runtime commands at their exact pins.
Keep #436's original ordinary bare-expression refusal intact. No source/token,
performance, binary-size or native-proof claim follows from this syntax change.
