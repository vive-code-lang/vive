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
Native qualification and complete qualified-source counts now follow below.

## Qualified observations and remaining cost

At matching source/tools `f8d31668`, inferred/explicit clients each pass
6 Reference/36 native observations plus 12/12 policy controls; generation passes
8/48 plus 24/24; both ambient outcomes pass 6/36 plus 12/12. Actual provider edits
pass 24 query/check receipts, eight source refusals and ten repaired contracts
across both engines. Forced callee exits pass 30/180 plus 14/14 controls.
These receipts reconstruct every original independent observation losslessly.

The separate native ordering receiver at `3b14c3ce` passes 4 Reference/12 native
cases plus 1/3 wrong-value controls, including the deliberately changed interface
after a crossing rename. Distinct nested outcomes pass 5/15 plus 2/6 controls:
`[7,11]` on nested success, `[13,19]` on nested refusal while the outer call
succeeds. Binding permutations preserve those values. Initial refusal preserves
the native `[17,29]` sentinels. Swaps on either nested outcome are independently
detected. These are selected finite observations, not a compiler proof.

All receipts are retained under `docs/spec/results/surface-result-row-*.json`.
The unchanged accounting at `2ff7f76c` measures:

| Client | Surface / Core tokens | Reduction factor |
| --- | --- | --- |
| Inferred | 48 / 103 | 2.15x |
| Explicit | 59 / 103 | 1.75x |
| Generation | 65 / 134 | 2.06x |
| Ambient | 62 / 124 | 2.00x |

Both fixed tokenizers agree. Provider-inclusive ratios are about 0.955–0.969;
selected-context ratios about 0.922–0.942. The aggregate/whole-agent gate remains
open, and this is not a stopping point. The next candidate can test whether
repeated nested `core.` qualifiers are redundant inside an operation already
bound to one checked provider. Such scoping must be deterministic, retain
qualified disambiguation and all metadata checks, and earn its own independent
execution and count receipts. It is not part of this implemented row profile.
