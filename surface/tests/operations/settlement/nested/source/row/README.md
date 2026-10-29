# Canonical named-result row experiment

Source and expectations were frozen at `91b2262f` before implementation.
The isolated row parser is now implemented; public admission remains closed.
This is the next experiment after the [qualified named control](../named/README.md)
failed its source-size gate. The [comparison](../RESULT-SCHEMAS.md) records prior
art and the alternatives. Core implementation and D56/C55 are unchanged.

```
finish = core.late_ack() {
  core.recycle() {
    core.fixture_read_generation() both {
      core.close_ready() both { return (reused:1, revision:value); }
    }
  } else { return (reused:0, revision:0); }
}
```

Collect the labels on every outer-success return before elaboration. Their
**ASCII identifier order** defines a vacant word-result frame. Each success leaf
must bind exactly that set once; values are bounded literals or full-width live
word transfers. Bare names keep membership semantics and must include every
remaining duty. Result labels on the initial refusal are rejected. Missing or
inconsistent branches reject; there are no defaults or hidden word conversions.
A header is outside this experiment: the previous explicit-header control stays
available through its separate research mode.

Result labels are semantic interface fields. Reordering bindings is harmless;
renaming a label can change ordered Core slots and must be treated as a changed
interface, never an alpha rename. This private probe grants no host export or
stable external ABI. The generation fixture deliberately calls its second field
`revision`, so the canonical row is `reused, revision` and the unchanged independent
observer keeps its original word meanings. It does not claim the earlier field
name `following` would sort after `reused`. Source/teaching costs must include
this ordering rule and any repair it causes.

A label cannot capture any actual frame slot, including one introduced only in
a sibling body. Uncalled provider declarations do not participate. An unrelated
call or an inserted opaque duty cannot change the word-label ordering. Existing
unlabeled membership returns keep their original meaning, and the row prepass
must not expand a shared `both` body exponentially. Keep all existing budgets.

The independent Opus 5.5 max review favored requiring the same label sequence
in every leaf. We reject that recommendation for this experiment: changing one
leaf's binding order would violate the existing frozen permutation behavior,
and a single-leaf permutation could silently change outputs. The review's
canonical-order warning is retained as the explicit interface-rename rule above.
Its suggestion to reject all positional alternatives as intent-unsafe is not a
proof: named same-type values can also be assigned incorrectly. Independent
behavior remains necessary for every candidate.

`cases.json` includes a fixed explicit-header control, binding permutation,
crossing rename, sixteen source refusals and distinct values on both nested
outcomes. The latter avoids an all-zero refusal result hiding a transposition.
The original allocation/stale-generation/ambient/provider-edit receivers remain
the acceptance tests. The raw spelling screen alone is not execution evidence
or an aggregate/whole-agent gate; explicit binding overhead still needs work.

The probe requires explicit `result_mode="canonical-row"`; the default named
header control and the positional research control keep their own modes. Eight
unit groups cover the frozen refusals, exact header comparison, branch/binding
permutations, semantic rename, provider discovery, legacy membership and finite
budgets. A 256-slot frame is accepted and the next slot rejects. The label prepass
visits shared bodies once; expansion still rejects over-budget continuations.
Native qualification and complete qualified-source counts are the next gates.
