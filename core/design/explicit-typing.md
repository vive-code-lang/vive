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

## Where the proof starts

The ordinary compiler directly uses the proven [type formation](../Vive/Core/Typing/Type.lean)
and [loan-origin](../Vive/Core/Loans.lean) decisions. For the full
graph, [`Typing.certify`](../Vive/Core/Typing.lean) asks admission to
propose annotations, then checks them against the allocated instructions,
recorded occupancy and unwind masks. The theorem covers explicit
annotations. It does not prove that source inference terminates or finds
annotations whenever they exist.

For example, a comparison can queue its success edge while its refusal
path clears a temporary and loops back. The next comparison can succeed
with the slot vacant. A stale success edge used to restore the earlier
live bit. The [regression](../tests/unit/CoreTyping.lean) checks the
recorded join and rejects a read of the cleared temporary. It also rejects
swapping two identically typed inputs when only one may supply the result
loan.

Open type parameters carry the corresponding structural requirements.
An open method has only its declared contract until the client selects an
implementation. The graph theorem assumes resolved layouts, primitive
semantics, host and imported worker contracts, and the correct selection
of concrete bodies. Separate coverage entries describe execution, worker
effects and lowering. This checker does not prove native code correct.
