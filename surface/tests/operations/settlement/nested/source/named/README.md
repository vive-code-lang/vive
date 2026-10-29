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
source locations, legacy contract comparison and control isolation. Matching source/tools `d413fd4f` now pass all five existing runtime profiles:
inferred and explicit each 6 Reference/36 native plus 12/12 policy controls;
generation 8/48 plus 24/24; ordinary and forced-refusal ambient calls each 6/36
plus 12/12. Every normalized command and observation matches the earlier
independent controls, with source/tool/profile labels updated for the actual run.

Both the named return form and the unframed membership form also pass the
independent ordering receiver: each has 3 Reference/9 native normal cases plus
1/3 wrong-value controls. Reordered bindings preserve `[1,2]`; ordinary refusal
leaves native `[17,29]` untouched; a deliberate same-typed value swap produces
`[2,1]` and is detected by the observer. The receipt queries the actual provider,
emits the isolated source, then checks and executes through Core and Clang
O0/O2/fatal ASan/UBSan. It does **not** use public Surface admission.

Reports: `surface-named-result-runtime.json`, `surface-named-result-order.json`
and its lossless `surface-named-membership-order.json` replay under
`docs/spec/results/`. Fresh provider-edit and forced-branch qualification follow below; no aggregate
efficiency gate is claimed.

## Cost result: retain as a control

The same qualified-source accounting at `26f93d33` uses both fixed tokenizers:

| Client | Surface / Core tokens | Reduction factor |
| --- | --- | --- |
| Inferred | 53 / 103 | 1.94x |
| Explicit | 64 / 103 | 1.61x |
| Generation | 72 / 134 | 1.86x |
| Ambient | 67 / 124 | 1.85x |

All four fail the minimum 2x client gate. Complete selected-context ratios are
about 0.93–0.95, with teaching, repair and whole-agent costs still unmeasured.
The record is `docs/spec/results/surface-named-result-counts.json`.

Keep this form as a correctness control while investigating less repetitive
result declarations. Compare deterministic labeled rows, distinct value-return
notation with an explicit shape, or ordinary named local transfer. None is
adopted yet. Each must preserve bare membership, all duties, full-width words,
provider-edit behavior and independent observations; shortening punctuation alone
cannot establish aggregate success. Public admission stays closed.

## Fresh provider edits and real refusal branches

At matching source/tools `5f28c8eb`, both declaration-query engines pass the
24 actual query/check receipts, eight source refusals and ten repaired contracts.
New provider outputs cannot disappear, a renamed formal invalidates stale explicit
bindings, changed exit custody invalidates `both`, and same-type caller duties
require explicit selection. The two-duty fixture takes both duties from its
caller; it never mints authority. This receiver checks admission, not native I/O.

Actual copied-provider refusal bodies separately pass 30 Reference/180 native
observations plus 14/14 wrong-policy controls, with leak checks and fatal
ASan/UBSan. Their complete command/observation receipts match the earlier
independent source receiver apart from the source/tool/scope labels. Reports are
`surface-named-result-edits.json` and `surface-named-result-refusals.json`.
These extend the correctness control; the failed size gate remains unchanged.
