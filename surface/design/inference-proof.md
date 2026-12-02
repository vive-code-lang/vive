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

## Where the constraints come from

An omitted private input has one type for all callers. Discovery follows
the result and argument types through calls. A newly known type wakes the
bodies waiting on it. The ordinary body checker diagnoses conflicts.

Lean checks that the [discovery worklist](../../core/Vive/Surface/Elaboration/PrivateInputs.lean)
terminates. Each scan either removes an unresolved class or decreases the
number of pending bodies. Merging classes combines their subscribers.
Only the first resolution of a class can enqueue subscribers. A temporary
created during a scan has no subscribers of its own. The lexicographic
measure uses both counts and is erased during compilation.

An outcome's tag has priority when the call has that outcome as its
context. Otherwise the name can denote a record, a conversion, a numeric
scheme or a procedure. Consider this pair of declarations.

```vive
pick[T](flag:Bool,x:T) -> T { if flag { return x; } return 0; }
pass(flag,x) -> A { return pick(flag,x); }
```

If `A` is a declared numeric domain containing zero, the return context
constrains `x` to `A`. The fixed parameter constrains `flag` to `Bool`.
Conversely, a scheme `less[T](x:T,y:T) -> Bool` gets no type for `T`
from its result. A call such as `less(1,2)` needs an operand with a known
numeric type. Repeated occurrences of `T` at one call share one variable.
Separate calls may request different domains, including domains with the
same bounds.

## Solver theorems

The [equality engine](../../core/Vive/Surface/Elaboration/Unification.lean)
maintains finite paths to roots. Lean checks termination of its recursive
lookup using this invariant. The proof is erased during compilation. Union
by rank, path compression and reuse of cells for known types remain enabled.

| Result | What it establishes |
| --- | --- |
| [`Unification.Represents.principal`, `equations_complete`](../../core/Vive/Surface/Elaboration/UnificationProof.lean) | The final classes represent every satisfying assignment. A finite sequence of equations over allocated variables succeeds exactly when a solution exists. |
| [`known_iff`, `History.represents`](../../core/Vive/Surface/Elaboration/Inference.lean) | A reported type is forced by all solutions. These facts compose from an empty store across allocations, equations, lookups and successive checks. |
| [`Unification.learn_correct`](../../core/Vive/Surface/Elaboration/UnificationProof.lean) | One private-input transfer adds exactly a compatible equality. If no assignment can satisfy it, discovery keeps the previous assignments and issues no wakeup. |
| [`Calls.selected_iff`](../../core/Vive/Surface/Elaboration/Calls.lean) | The selector in both discovery and checking chooses exactly the first applicable call head for the context supplied. |
| [`Calls.slot_exact`, `Calls.instanceArgument_iff`](../../core/Vive/Surface/Elaboration/Inference.lean) | Fixed positions keep their types. Specialization reads a numeric argument only when every solution agrees on the binder. |
| [`Defaults.solve_correct`](../../core/Vive/Surface/Elaboration/DefaultsProof.lean) | Only hints for previously undetermined operands become equations. |
| [`inference_iff`, `solveConstraints_possible`](../../core/Vive/Surface/Elaboration/Inference.lean) | Joint success for a legal interval is equivalent to the decision rule above. For a rigid numeric binder the accumulated requirements describe exactly the permitted intervals. |
| [`NumericRequirements`](../../core/Vive/Surface/Elaboration/Numeric.lean) | Updates for negation, counted loops, wrapping, operand literals and stored constants express the corresponding bounds. The possibility test detects whether any legal interval remains. |

These results require allocated indices, a well-formed starting store and
normalized numeric requirements. The empty store and initial requirements
satisfy those conditions. The proved operations preserve them.

## Proof for one source body

Run `./dev coverage FILE --entries` from the repository root. For a
retained brace body, `sourceTyping` checks its resolved source tree,
closed signature and site annotations. The compiler can construct this
proof on demand without rerunning inference for each node. A failed check
reports the first unsupported site.

[The reader](../../core/Vive/Surface/Annotation.lean) returns a
`Certificate` whose `body` derives the independent [expression](../../core/Vive/Surface/Annotation/Expressions.lean)
and [statement](../../core/Vive/Surface/Annotation/Statements.lean)
typing rules. These rules visit every branch. They check lexical reads and
shadowing, outcome payloads, matching error types on propagation, task
launch and await types, byte and word views, host projections, and record
fields. A bare return refuses without a result.

- `Typed.recorded` entails a real site annotation for every derived
  expression. A launch binds the worker's result. Its wrapper and the
  observation name are syntax with no independent value type.
- `Typed.procedure` relates ordered argument types to the selected
  signature. An editable byte view can satisfy a read-only byte parameter.
  Other arguments must have the declared type.
- `Typed.numericInstance` and [`Instantiates.unique`](../../core/Vive/Surface/Annotation/Calls.lean)
  check the caller and site, the authored template header, and the unique
  nominal argument at all its binder positions.
- [`certify_iff`](../../core/Vive/Surface/Annotation/Decision.lean)
  proves that the reader succeeds exactly when these rules admit the
  supplied annotations. The converse follows by induction on the
  derivation. Lean checks termination on the finite source tree.

## Limits

The finite constraint problem is decidable. An absent anchor is a
failure of uniqueness. For example, adding the missing domain annotation
can resolve `1 < 2`. A missing context on an outcome constructor can
likewise prevent selection even when a later use would suggest a type.

The source theorem checks one concrete elaboration. It starts with
resolved names, declarations, schemas and closed signatures. It doesn't
prove that the parser, resolver, private-input worklist or specialization
loop will find every derivable annotation, or that the whole compiler
terminates. Framed bodies, providers and unused open schemes have no
brace-body certificate. Checking a call against a signature doesn't
certify the callee's body. Constant evaluation, successful control
transfer, ownership, task settlement, lowering and execution have
separate obligations.

No undecidability theorem about Vive inference follows from these limits.
A different rule that required deciding whether an unrestricted,
Turing-complete program terminates would include the halting problem.
The rules here never ask that question.

## Reproduce

From `core/`, run

```sh
lake build +unit.SurfaceInference Vive.Surface.Frontend
lake env lean --run tests/integration/tooling/SourceTyping.lean
```

The second command tries Git-tracked `.vive` files with brace-module
headers through normal module loading and frontend admission. Local
imports take precedence over `surface/std`. It uses no external
provider or package manifest. It reports load failures, admission
failures and admitted roots separately, then checks the statement bodies
in each admitted closure, including private helpers and closed instances.
An import reached from two roots counts twice. Append `details` to see
individual load and admission failures.
