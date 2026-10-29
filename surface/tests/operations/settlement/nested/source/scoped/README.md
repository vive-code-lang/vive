# Checked provider scope experiment

Controls frozen at `f88baa41` before implementation. The isolated parser now
implements them; public admission remains closed. The preceding
[canonical row](../row/README.md) qualifies its semantics and complete costs;
this experiment asks whether repeating `core.` inside one checked operation is
necessary. It does not infer an operation's intent or add a provider.

```
finish = core.late_ack() {
  recycle() {
    fixture_read_generation() both {
      close_ready() both { return (reused:1, revision:value); }
    }
  } else { return (reused:0, revision:0); }
}
```

The initial operation must explicitly select `core.NAME`, bound to the supplied
checked library. Within that standalone operation body, a bare call resolves
only in that same provider's callable namespace. `core.NAME` remains the explicit
form. There is no search among imports, providers, values, tasks or global names.
The declaration still supports only one provider; richer module composition is
separate work. A bare call equal to the private Surface entry name rejects;
qualify it when the intention is a same-named Core procedure. Intrinsic `drop`
keeps its existing grammar; a provider procedure of that name needs qualification.
Local words are not callable and cannot change this provider binding.

Fresh checked metadata still determines procedure visibility, complete slots,
exact anchors, both outcomes and unique role selection. Missing/ambiguous duties
still reject; word inputs still require explicit bindings. All result-row,
refusal, collision and budget rules remain unchanged. The emitter must produce
the same checked Core as the fully qualified row, with source maps pointing to
the actually authored call. This is ordinary lexical scoping applied narrowly,
not a novel type inference or ownership claim.

`cases.json` fixes qualified/unqualified controls, six refusals and scope/origin
holdouts. The original lifecycle, actual provider-edit and forced-refusal
receivers remain independent acceptance tests. Count pinned complete source and
shared context only after execution; new scoping instructions and repairs remain
unmeasured whole-agent costs. No minimum gate or public admission follows from
removing a few repeated qualifiers.

Select the research mode explicitly with `result_mode="scoped-row"`. Six unit
groups cover the frozen refusals, exact qualified-Core comparison, collision
repair, fixed provider scope, existing-mode isolation and actual source maps.
The full Surface suite passes 532 tests. Native/provider-edit execution and
complete qualified-source accounting remain pending; do not infer a new measured
factor from the shorter examples alone.
