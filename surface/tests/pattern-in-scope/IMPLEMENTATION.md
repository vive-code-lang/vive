# Checked continuation elaboration

This slice composes scalar Result pattern bindings with an existing private
resource scope. It reuses ordinary Core calls, matches, guards and finalizers.
The independently authored expectations in this directory define the behavior;
component agreement alone does not establish runtime correctness.

The transform records each eligible pattern's original syntax identity inside
the actual parsed program. Private ordinary checking resolves its Result,
binders and terminal fallback; the existing ownership walk identifies eligible
failure exits. A closed function-name set adds a one-owner restriction to that
walk. It grants no exception to ordinary custody, and ordinary errors take
precedence over collected profile violations.

For a checked pattern, reconstruction places the remainder of its actual
immediate statement list inside the selected ordinary match arm exactly once.
It returns from that list reconstruction immediately, preserving one RHS
execution, prefix order and one lexical continuation. Private checking occurs
before this movement so the nested representation cannot accidentally permit
an originally duplicated local. Existing using expansion gives the acquired
region its ordinary arm scope: pre-marker locals may still be shadowed, while
same-acquired-region duplicates retain their original rejection. New syntax has fresh types and bindings. A
final ordinary Checked construction repeats all typing and custody checks
without the private failure callback.

Only unmarked pattern helpers require raw restoration. Every pattern-bearing
function contributes to the cumulative raw preflight before any helper clone.
The final shared scope budget charges normalized helper syntax and all mixed
continuations and cleanup nodes. The independent exact8192/8193 programs cover
both policies and pattern/match forms; older cumulative controls remain intact.

The first admission slice is deliberately bounded. The Result pattern follows
one using marker in a root-defined function's immediate authored block. Scalar
and fallible prefixes, either tag, wildcards, local Result RHS, distinct scalar
error domains and successful consumed-owner fallback recovery retain their
ordinary contracts. Named sums, loops, imported mixed functions and explicit
Core targets/instances are excluded. Typed explicit consuming prefixes and
consuming pattern RHS calls reject;
old nonmixed profiles keep their previous rules.

Source-only checks use a real retained Reader declaration capture with process
and live-query sentinels. Their component pass is separate from fresh provider
admission, Reference/native histories, ordinary CLI/editor behavior and cost
qualification. Transition/owning-variant closure controls remain metadata-only.
Historical C12 and earlier unrelated-function refusals stay frozen; explicit
migration records adopt their exact Source without rewriting old receipts.

The #318 repair replaces recursive suffix descent and repeated list slicing with
an explicit continuation stack. It preserves fresh-name and Node-charge order,
selected-arm processing and one-tail movement. Raw-valid oversized chains now
reach the existing final `S_LIMIT`; no new depth cap, recursion-limit change or
admission widening is introduced. The four regression methods preserve near-limit
checking, the separate emission-slot limit and ordinary error priority.

The [runtime summary](results/runtime-summary.json) records the completed
optimized-Source campaign at its original producer. The later Source fix has
separate committed tests; normal-Source product correspondence and actual
editor/edited-file gates remain open. The paired Source/Core contracts and ABI
remain compatible because the original bounds and accepted language are unchanged.
