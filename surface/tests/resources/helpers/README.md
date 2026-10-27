# Private helpers with a retained owner

This is an **experimental implemented** slice, frozen at `66c4d35` before lowering. Reuse the existing `edit`
parameter mode for one explicitly typed opaque owner in a private Surface body:

```vive
relay(edit h:ExitResource) -> Result[Value,Code] {
  return inspect(h);
}
```

The helper retains that exact owner on every ordinary return and on the private
Core error edge used for a modeled Surface trap. It may invoke admitted `edit`
operations and nested private helpers, but cannot consume, copy, replace, return
or acquire a second owner. Public owner parameters, private `take` bodies, loans,
owner-valued returns, recursion and cancellation remain outside this first slice.

Shared lowering must use a typed Core owner formal live on both exits. The
helper's trap propagates with custody retained; the caller selects its finalizer
once. Inline lowering must have the same behavior without copying the owner.
Arguments still evaluate left to right, before entering the helper. Scalar and
copyable-outcome parameters retain their independent snapshot semantics.

The client reuses all thirteen literal cases from `../exit-policy.json` unchanged.
Its nested `relay` → `inspect` → Core read path must preserve early returns,
ordinary error zero, combined causes, acquisition refusal and caller cleanup
after a checked conversion traps inside the helper. Native order, liveness,
finalization counts and untouched trap outputs remain independently observed.
Eight source edits reject unsupported custody operations and caller use after
consumption. Both Clang/GCC pass 26 reference/78 native observations each against
the unchanged oracle. Private `take` bodies remain outside this slice. Retained
loops are separately admitted and tested by [S-OWNER-005](../../../spec/SPEC.md#s-owner-005).

This adds no new keyword or implicit cleanup/error policy. It is a compositional
capability, not an established token reduction. Core admission and actual
reference/native execution remain required. Future `take` helpers need a separate
both-exit cleanup and caller-error contract; do not infer them from this profile.


Later mixed copyable-outcome/owner parameter-order and helper-local `?` controls
pass the same thirteen cases with both compilers. Private error propagation
retains the helper input; the caller still owns ordinary finalization. The
parameter seed deliberately distinguishes tag/payload swaps. These source
variants are later qualification, not part of the original source freeze.

Two edits to actual generated shared Core provide independent controls: dropping
the retained owner rejects admission; routing the relay's trap edge to success
still admits, but the frozen behavior oracle detects the false ordinary result.
The latter still closes once and preserves event order, so a cleanup-count-only
check would miss it. C/native faults remain outside this modeled-trap contract.

```sh
python3 surface/tests/resources/owned/replay.py --binding direct --owner-helpers \
  --lake /path/to/lake --cc clang --artifacts /tmp/vive-owner-helpers \
  --report /tmp/vive-owner-helpers.json
python3 surface/tests/resources/helpers/controls.py \
  --generated /tmp/vive-owner-helpers/shared.vive --cc clang \
  --artifacts /tmp/vive-owner-controls --report /tmp/vive-owner-controls.json
```

Add `--owner-helper-propagation` to replay the later mixed-parameter/propagation
source. Reports keep their actual Core tool and Git bases; rebuild and rerun after
relevant incoming compiler changes before claiming current compatibility.
