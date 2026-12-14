# Bounds proved at a call

A procedure that constructs two adjacent runs can give its merge worker enough information to avoid testing the same bounds on each load and store. The native compiler looks for an ordinary call whose caller computes each endpoint by adding the smaller of a width and the unsigned distance to a common limit. For example, `middle := first + min(width, n - first)` can hold the selected width in a temporary before writing the endpoint. Each width may be a register or an unsigned literal. Either order of operands in the addition or minimum works. Both strict and inclusive comparisons can select the minimum. All arithmetic uses Vive's wrapping word semantics.

The compiler checks three properties before selecting a worker at a particular call.

1. Every path into the call executes both clamps on a branch that establishes the base is at most the cap. Either a forward comparison or the false edge of its reverse can establish that order. No path enters halfway through either calculation. The first, middle and stop words reach the callee in that order.
2. Each required owner extent covers the common limit. The analysis obtains the limit from an allocation operand or from the observed length of an incoming owner or span. It tracks moves, stored cells and ordinary calls that preserve the owner header through either return. A call with byte-window arguments clears these facts. Its preflight and descriptor restoration still run normally.
3. The worker consumes one element from either input run per emitted element. A forward analysis proves that the relevant output cursor stays in bounds at each selected store, including when the output and input cursors advance in different instructions.

The caller then calls a private specialized worker directly. Its checks for the proved accesses disappear. Other sites call the ordinary worker and still observe source-order failures and any preceding writes. Every exported signature stays the same.

Two buffers each large enough for a run stay large enough after
[a generic swap](../../../std/swap.vive), even though their identities
change. Every live header returned by a local worker that starts with
vacant locals and only moves values must come from an argument.
When every argument has the same lower bound and the worker cannot
change the bound, the caller keeps it on either return. This rule
works across branches and loops in the worker. It needs no knowledge
of its name or the permutation it performs.
[Return proof](../../../Vive/Core/OwnerReturns.lean)

Each callee's range and store analyses run once per export. The compiler reuses the resulting tables to select call sites, to reserve generated symbols and to emit the worker. It groups eligible calls by procedure name, so ordinary procedures skip the store analysis entirely.

[Call-site proof](../../../Vive/Core/CallBounds.lean) · [Control-flow proof](../../../Vive/Core/Clamped.lean) · [Unsigned endpoint arithmetic](../../../Vive/Core/ClampedArithmetic.lean) · [Owner capacities](../../../Vive/Core/OwnerCapacity.lean) · [Output stores](../../../Vive/Core/ConservedReference.lean) · [Interpreter histories](../../../Vive/Core/ReferenceHistory.lean)

## Reproduce

From `core/` with a built compiler, run the alternating weave against its independent model.

```sh
CC=gcc python3 bench/optimizer/call-bounds/check.py
CC=clang python3 bench/optimizer/call-bounds/check.py
CC=gcc python3 bench/optimizer/call-bounds/check_measured.py
CC=gcc python3 bench/optimizer/call-bounds/check_forms.py
python3 bench/algorithms/check_stable.py --sanitize
```

The weave alternates two runs by comparing the distance traveled in each one. Its oracle checks every visible destination cell through a digest, including after refusal. Variants bypass the first clamp, reverse the minimum, shrink the destination, or exchange owners on both exits from a nested call. A trusted foreign function exercises a name that becomes unavailable only when the corresponding specialized worker is emitted.

[Alternating weave](weave.vive) · [Model and native checks](check.py) · [Owning stable sort](../../algorithms/stable.vive)

The measured-input fixture passes an existing owner or a span with up to three skipped words into a nested caller. That caller reads its input length and allocates the destination. A second variant replaces the destination through a call before the clamp. The model checks the partial digest when that destination has only one word. [Measured fixtures and oracle](check_measured.py)

[Native, compiler and reference measurements](RESULTS.md)

[Incoming owner and span measurements](MEASURED.md)

[Compilation cost with repeated callers](PLANNING.md)

[Equivalent clamp forms and their costs](FORMS.md)
