# Which Surface inference decisions are proved?

The Lean proof covers the constraint solver that the Surface frontend calls.
A solution assigns a type to each variable. An annotation fixes its type.
An equality requires two variables to have the same type, including the
identity of each named domain. Equal numeric bounds alone never identify two
names.

## Decision rule

1. Solve exact annotations and equalities. Each connected group with no
   annotation is free. A group cannot have conflicting annotations.
2. Use a conversion's target as a hint only when the equations leave its
   operand free. All hints on that group must agree.
3. Require a unique type for each operation that needs one. Check the
   numeric, scalar, wrapping, signed, counted-loop, binding and assignment
   restrictions against those types.

For example, when `N` is the only declared domain, `return 1 < 2` still
doesn't say which numeric type the two operands have. `return N(1) < 2`
does. Similarly, `A(u)` and `B(v)` can be valid conversions from a known
type. If a later equality connects `u` to `v` and nothing fixes their type,
the two hints conflict. The [compiler regression](../../core/tests/unit/SurfaceInference.lean)
exercises both cases.

## Theorems and scope

The [equality engine](../../core/Vive/Surface/Elaboration/Unification.lean)
maintains finite paths to roots. Lean checks termination of its recursive
lookup using this invariant. The proof is erased during compilation. Union
by rank, path compression and reuse of cells for known types remain enabled.

| Result | What it establishes |
| --- | --- |
| [`Unification.Represents.principal`, `equations_complete`](../../core/Vive/Surface/Elaboration/UnificationProof.lean) | The final classes represent every satisfying assignment. A finite sequence of equations over allocated variables succeeds exactly when a solution exists. |
| [`known_iff`, `History.represents`](../../core/Vive/Surface/Elaboration/Inference.lean) | A reported type is forced by all solutions. These facts compose from an empty store across allocations, equations, lookups and successive checks. |
| [`Defaults.solve_correct`](../../core/Vive/Surface/Elaboration/DefaultsProof.lean) | Only hints for previously undetermined operands become equations. |
| [`inference_iff`, `solveConstraints_possible`](../../core/Vive/Surface/Elaboration/Inference.lean) | Joint success for a legal interval is equivalent to the decision rule above. For a rigid numeric binder the accumulated requirements describe exactly the permitted intervals. |
| [`NumericRequirements`](../../core/Vive/Surface/Elaboration/Numeric.lean) | Updates for negation, counted loops, wrapping, operand literals and stored constants express the corresponding bounds. The possibility test detects whether any legal interval remains. |

This is a decision problem over finite constraints. The proof requires
allocated variable indices, a well-formed starting store and normalized
numeric requirements. The empty store and requirements satisfy those
conditions. The proved operations preserve them. The proof doesn't infer
a type by trying domains or search all overloads. It doesn't establish that
every parsed source program emits the intended constraints, that the
entire compiler terminates, or that arithmetic executes correctly. A missing
anchor is an ambiguity under the stated rules, not an undecidability result.

From `core/`, run `lake build +unit.SurfaceInference` to build the proof
and check its source examples. The compiler calls the same [solver](../../core/Vive/Surface/Elaboration/Solver.lean)
for ordinary bodies, private arguments and numeric specializations.
