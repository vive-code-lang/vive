# Checking explicit Core

Use `vive coverage FILE PROCEDURE` to check an export. For a concrete
entry the query selects the workers that run. For a generic entry it
checks the named declaration graph. The result identifies the first
unsupported body or instruction if validation fails.

## What the checker decides

[`Typing.WellTyped`](../Vive/Core/Typing/Rules.lean) describes a resolved
Core graph with explicit annotations. An annotation gives the incoming
slot and loan states at a program counter, known sparse vacancies,
and the permissions and grants used by the graph.
[`Typing.check`](../Vive/Core/Typing/Check.lean) is a terminating decision
procedure. Its theorem states

```lean
Typing.check graph entry notes = .ok () ↔ Typing.WellTyped graph entry notes
```

The rule for a body requires an entry context. The rules for instructions
check operands and require a compatible context on every possible outgoing
edge. Refusal before entering a windowed call preserves the original frame.
An entered call has the callee's two declared exits. An omitted sparse
refusal needs a vacancy fact carried by every predecessor. Structural
permissions must cover every reachable component, even in recursive
storage. Protocol checks split the grants and rejoin all worker outcomes.

These are local checks on finite tables. Recursive calls and loops do
not require a bound on execution depth.
[`reachable_typed`](../Vive/Core/Typing/Rules.lean) proves that a path
starting at the named entry cannot reach a missing or ill-typed context.
[Further consequences](../Vive/Core/Typing/Consequences.lean) give the
caller's unpassed slots on each return, the required result origins, and
the vacancy of a consumed destination ticket at the fill continuation.

## Inferring the contexts

[The graph reader](../Vive/Core/Typing.lean) reconstructs incoming
contexts directly from the allocated instructions. Its main theorem is

```lean
(Typing.certifyWith graph entry plan).isOk ↔
  ∃ notes, Typing.Implicit graph entry plan notes
```

`Implicit` requires well-founded nominal specialization, the supplied
preservation plan, a derivation of the frames from each body’s entry,
and `WellTyped`. The quantifier includes all finite assignments of
structural permissions, shared
inputs, fault effects and protocol grants. `certify_iff` specializes
this result to the plan chosen by the compiler. The checker validates
that plan too. Completeness concerns that choice of plan.

One [derivation round](../Vive/Core/Typing/Propagation.lean) takes the
least extension of the current table that includes every outgoing
`Next` edge. Different reads merge their possible parents in slot
order. A forgettable value with no parents can lose definite occupancy. Other
incompatible states have no join. A vacancy fact survives only if
incoming paths agree. Losing it can enable another refusal edge.
Every change consumes some of the table’s remaining precision.
[The rank proof](../Vive/Core/Typing/Join.lean) lets the executable
worklist run until stable, with no iteration limit. It revisits only
instructions whose context changed.

`certified_procedure` identifies the [principal solution](../Vive/Core/Typing/Principal.lean)
in the returned certificate. `Flow.Solution` specifies slot bounds,
entry and successor constraints over any assignment of contexts.
It allows different parent orderings and incomplete tables at dead
instructions. `Flow.explicit` shows that every checked annotation
satisfies these constraints. `Flow.solution_iff` decides whether
any such solution exists. The inferred one is the most precise.
[The transfer proof](../Vive/Core/Typing/Monotone.lean) covers every
operation. It follows intermediate windows through a retiring group of
descriptors and keeps the exact parents of a partitioned record.

Local operand and exit rules and the recorded masks must also hold
on the inferred table. This distinction matters if a caller supplies
a damaged graph. For example, a single assignment to an unused word
makes it live at the return. Falsifying the return's occupancy bit
allows an explicit annotation with unknown occupancy. The inferred
table instead identifies the mismatch with the actual assignment.

[Grant inference](../Vive/Core/Typing/Authority.lean) handles both
call exits, window preflight, all four worker outcomes and unstarted
workers. A grant must agree exactly at a join. Each reachable
instruction therefore needs at most one visit. The inferred grant map
satisfies the protocol rules whenever any map does.

`certified_sites` proves that, once a body is entered, the reader
records exactly the sites reachable through the typing rules. A
disconnected cycle cannot introduce a requirement.
`certified_minimal` and `certified_grants` compare the result with any
valid explicit annotation using the same preservation plan. Every
such annotation includes the inferred faults, structural permissions
and shared inputs, and agrees on each grant the reader assigns.

## Starting without admission masks

`Typing.reconstruct` takes the resolved declarations, allocated
instructions and a preservation plan. It infers the contexts once
and constructs live-slot and unwind masks before checking the graph.

```lean
(Typing.reconstruct graph entry plan).isOk ↔
  ∃ labels notes, Typing.Implicit (Typing.Masks.mark graph labels) entry plan notes
```

The result contains the graph and its typing derivation.
`resolved_erase` proves that replacing or removing the original
masks does not affect existence. `Masks.infer_iff` gives the
corresponding result for any fixed explicit annotation.

The usual coverage query checks the original graph.
`Reconstruction.agrees_iff` proves that, once reconstruction
succeeds, the original passes exactly when its live bits and
duplicate-free unwind obligations agree at every inferred site.
`certified_masks` gives this agreement directly from the ordinary
reader. [`Masks.admitted_order`](../Vive/Core/Typing/Masks.lean)
also gives literal equality of the unwind list in the order
emitted by `Check.flow`. Reconstruction shares that order and can
encode wide frames as arbitrary-precision integers. The agreement
proof covers the compiler’s indexed words too.

## Termination and the compiler boundary

The reader first checks the declared field types for growing cycles.
[`Nominals.admits_iff`](../Vive/Core/Typing/Growth.lean) proves that
every parameter edge which adds a type constructor has no return
path. A field such as `slots<Tree<T>>` can occur inside `Tree<T>`.
A field of type `slots<Tree<cell<T>>>` would generate ever larger
instances and violates the rule.

The [finiteness proof](../Vive/Core/Typing/Nominals.lean) assigns
ranks to nominal parameters and bounds the possible substitutions
using the original field and operand types. These sets are used only
in the proof. The executable walks the actual
[structural and alias obligations](../Vive/Core/Typing/Contracts.lean)
and [fault dependencies](../Vive/Core/Typing/Faults.lean).
`contracts_terminate` proves these walks return even if no typing
exists. Together with frame and grant inference this gives a
terminating decision for `∃ notes, Implicit graph entry plan notes`.
[The plan solver](../Vive/Core/Preservation.lean) follows each demanded
input through calls and solves both exits together. Every dependency
comes from a finite argument list. A requeue removes a claim, and the
remaining worklist shrinks between removals. `CallFrame.infer_iff`
proves that an input is preserved on an exit exactly when some closed
plan can justify that fact. The test considers all syntactic paths to
that exit. It can miss a property that needs a value-dependent argument
or knowledge of an opaque body.
Clients with explicit structural, alias and fault contracts can also
use [`Typing.infer`](../Vive/Core/Typing/Inference.lean).

The ordinary compiler uses the proven [type formation](../Vive/Core/Typing/Type.lean)
and [loan-origin](../Vive/Core/Loans.lean) decisions. The proof reader
reconstructs frames independently of admission and checks them against
the actual occupancy and unwind masks. Its result does not establish
completeness of the source resolver or the optimized mask producer.

For example, a comparison can queue its success edge while its refusal
path clears a temporary and loops back. The next comparison can succeed
with the slot vacant. A stale success edge used to restore the earlier
live bit. The [regression](../tests/unit/CoreTyping.lean) checks the
recorded join and rejects a read of the cleared temporary. It also rejects
swapping two identically typed inputs when only one may supply the result
loan.

Open type parameters carry the corresponding structural requirements.
An open method has only its declared contract until the client selects an
implementation. If a default can be replaced, its body alone cannot
justify omitting a refusal edge. [`selected_exit`](../Vive/Core/Typing/Consequences.lean)
connects that guarantee to the body selected at the concrete call.
The graph theorem assumes resolved layouts, primitive
semantics, host and imported worker contracts, and the correct selection
of concrete bodies. Separate coverage entries describe execution, worker
effects and lowering. This checker does not prove native code correct.
