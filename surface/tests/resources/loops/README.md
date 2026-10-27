# Retaining a reader through a loop

This is a **source-only candidate**, frozen before the ownership-checker and
emitter change. It reuses ordinary `while`, `break` and `continue`; no new syntax
is proposed. The current implemented owner profile rejects live-owner loops.

Every condition, back edge, break and continue must preserve the same set of
available owner bindings. A private `edit` helper also retains its input on every
ordinary return. An owning caller may return after consuming its owner; that
terminal path must not change the cleanup responsibility on the loop's separate
zero-iteration exit. Acquisition inside a loop, replacing an owner and abandoning
custody remain refused. Native faults, cancellation and general loans remain out
of scope.

The frozen cases cover zero iterations, three successive reads, continue before
reading, break after a read, a private helper's early return, ordinary EOF/error
zero, combined cleanup errors, condition/body/payload traps and a caller's early
return. `early(0, _, 7)` must still close on its post-loop conversion trap even
though the loop body would consume the owner if executed.

The native observer must read actual bytes from a temporary file and check exact
read order, the stable file identity, cleanup count, remaining liveness and
untouched public outputs on traps. A configured Core reference provider models
read positions separately. Expected observations remain literal and independent
of generated source. Full Surface → Core → reference/native execution is unrun.
This is a bounded synchronous loop contract, not proof of termination, arbitrary
loop invariants, OS-fault cleanup or general native refinement.
