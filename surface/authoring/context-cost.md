# Selected context: measure the whole exchange

The first read-only context query is useful for inspecting private contracts,
but its structured output is not universally smaller than source. This twelve-task
development diagnostic includes all six original scalar pilot sources, three
existing outcome helper selections and three resource helper selections. It is
not a held-out study or a test of an agent's maintenance success.

The control reads exact complete source plus its revision. The candidate requests
a selected function's context and, where listed, makes a second request expanding
a helper body. Count every compact JSON request and reply, including the repeated
body and contracts in an expanded reply. The raw requests and replies are retained
in [the report](../../docs/spec/results/surface-context-cost.json).

| Task | cl100k ratio | o200k ratio | Requests |
| --- | ---: | ---: | ---: |
| triangle | 1.708 | 1.692 | 1 |
| difference | 2.131 | 2.119 | 1 |
| clamp | 1.852 | 1.833 | 1 |
| implication | 2.286 | 2.273 | 1 |
| tariff | 1.754 | 1.738 | 1 |
| compose | 1.845 | 1.835 | 1 |
| policy-join | 0.478 | 0.477 | 1 |
| event-project | 0.394 | 0.391 | 1 |
| combine-and-policy | 1.193 | 1.198 | 2 |
| retained-reader | 1.466 | 1.490 | 2 |
| uncertain-observation | 0.610 | 0.617 | 1 |
| nested-owner-helper | 1.390 | 1.401 | 2 |

The median selected/full ratio is **1.587 / 1.591**: the selected treatment costs
more overall. Two private leaf selections use under half the control's tokens,
but metadata overhead loses on tiny sources and a second round trip erases gains
on the composition cases. These are transport-neutral retrieval counts; tool
schemas, provider framing, teaching, reasoning, repairs and additional behavior
context are excluded. Neither whole-agent savings nor the Surface/Core minimum
2x gate follows. Provider source and its fixture import are added once in each
cold total; foreign C implementations and builtin storage semantics are excluded.

Next test explicit retrieval of the selected body's reachable Surface helpers in
one request. Keep the original cohort and observations. Do not silently omit
behavior an edit needs or label signatures as behavior summaries. Compare both
retrieval forms with the same plain-source control, and retain small-file losses.

```sh
.venv/bin/python surface/authoring/context_cost.py --lake /path/to/pinned/lake \
  --report /tmp/vive-context-cost.json
```
