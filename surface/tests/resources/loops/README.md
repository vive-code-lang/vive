# Retaining a reader through a loop

This **experimental implemented** slice was frozen at `bc8d751` before the
ownership-checker and emitter change. It reuses ordinary `while`, `break` and `continue`; no new syntax
is proposed. The bounded owner profile now admits loops whose continuing edges preserve custody.

Every condition, back edge, break and continue must preserve the same set of
available owner bindings. A private `edit` helper also retains its input on every
ordinary return. An owning caller may return after consuming its owner; that
terminal path must not change the cleanup responsibility on the loop's separate
zero-iteration exit. Direct acquisition or owner transitions in the loop body, replacing an owner and abandoning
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
of generated source. Both strategies pass actual Surface → Core → reference/native execution with
Clang and GCC: 40 reference and 120 native observations per compiler.
This is a bounded synchronous loop contract, not proof of termination, arbitrary
loop invariants, OS-fault cleanup or general native refinement.

The unchanged historical `owner-loop` fixture in `../owned/rejections.json`
contains only `while false {}` before explicit close. This capability deliberately
promotes that source from unsupported to admitted. Its old recorded refusal stays
historical; the unit suite checks its new admission explicitly, and the older
owner replay checks both generated Core forms under `promoted_sources`. All
remaining historical refusals are preserved. The new literal loop corpus checks
runtime custody instead of merely deleting the former negative assertion.

## Replay

```sh
python3 surface/tests/resources/loops/replay.py --lake /path/to/lake \
  --cc clang --artifacts /tmp/vive-loops-clang --report /tmp/vive-loops-clang.json
```

Repeat with GCC and a fresh output directory. Six source refusals, eight missing/
wrong provider grants and an admitted wrong-break control also pass. The latter
includes a value that should have been skipped; it preserves event order and
exactly one close, so the behavior oracle must check the result as well.
The older owner-helper replay still passes 26 reference/78 native observations
per compiler and records both Core admissions of the promoted empty loop.


Run with `--require-clean-source` for a committed-source replay. The report records
Git commit/tree and tracked-clean status before and after execution, and this mode
rejects a changed or dirty tracked source state. It is a cooperative provenance
check, not an attestation of tools, ignored artifacts or filesystem changes that
were made and undone between checks. Earlier precommit runs keep their actual
base revision; their later `implementation_commit` link identifies the retained
implementation, not a cryptographic receipt for the prior effective worktree.
