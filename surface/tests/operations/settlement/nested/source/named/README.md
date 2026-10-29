# Explicit result frames: compatibility candidate

These sources were frozen at `8d7c50c8` before implementation. The isolated
parser now implements them; they remain outside the public Surface loader. D56/C55 and both language specifications retain their existing
admission rules; Core needs no implementation or contract change for this probe.

```
finish -> (reused, following) = core.late_ack() {
  core.recycle() {
    core.fixture_read_generation() both {
      core.close_ready() both { return (reused:1, following:value); }
    }
  } else { return (reused:0, following:0); }
}
```

The header declares ordered, initially vacant, unanchored word results for the
initial operation's **success** exit. Names identify destinations; the order of
named bindings in a return does not reorder the contract. Every success leaf
must bind each destination exactly once, using a bounded literal or moving a
live full-width word. The source word becomes vacant. No casts or narrowing.
A missing success body, duplicate/unknown result, occupied destination, reused
source, nonword value or unreturned duty rejects. Refusal-result headers remain
outside this first profile; an initial refusal still preserves all live duties.

Bare returned names always assert live membership. Without a header they retain
the public order: incoming roles, introduced locals, then original provider
outputs. A nested call must not silently select positional interpretation.
With a header, word outputs require named bindings; nonword duties remain bare,
explicit members. Header names cannot shadow actual frame slots or be populated
by local assignments/calls. An unrelated provider declaration cannot rename a
result. The exact root remains implicit.

Omitted incoming **word** roles are refused in this candidate: one unanchored
word is insufficient evidence of its semantic purpose. Bind those explicitly.
Unique checked nominal type plus exact anchor still supports omitted resource
roles; all newly produced duties remain obligations. Named bindings cannot prove
that an agent intentionally chose the right same-typed value; independent
behavior tests must still catch incorrect policy.

This design follows a bounded read-only Opus 5.5 max review, evaluated against
the actual public membership contract. Some suggested restrictions are already
ensured by checked type projection; the source cannot manufacture anchored words.
We do not adopt global name bans or claim general intent inference.

`cases.json` fixes legacy/named ordering, 20 refusal neighbors and eight metadata
holdouts. Run the existing full-width generation, forced-outcome, provider-edit
and independent native ordering receivers before public admission. Preserve the
prior positional experiment as an explicitly selected research control, never
an automatic mode chosen from a body. Recount complete source and shared context:
new header/binding tokens cannot inherit the earlier 42/103 claim.

The default `operation_source.parse/probe` mode is now this named candidate.
Earlier receivers select `result_mode="positional-control"` explicitly to retain
the original research alternative. Neither path is connected to the public
loader. Eight test groups cover the frozen neighbors, provider changes, actual
source locations, legacy contract comparison and control isolation. Native
qualification of this new form is still pending; syntax tests are not execution.
