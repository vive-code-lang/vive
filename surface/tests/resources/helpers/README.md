# Private helpers with a retained owner

This is a **preimplementation source contract**. Reuse the existing `edit`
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
consumption. Freeze these cases before changing admission or either emitter.

This adds no new keyword or implicit cleanup/error policy. It is a compositional
capability, not an established token reduction. Core admission and actual
reference/native execution remain required. Future `take` helpers need a separate
both-exit cleanup and caller-error contract; do not infer them from this profile.
