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

## Single-request follow-up

`--dependencies` retrieves the selected body's reachable Surface callees in one
response. The same twelve selections now take one request each; foreign binding
bodies stay external. The retained [second report](../../docs/spec/results/surface-context-dependencies.json)
keeps the original measurements separate.

| Task needing expansion | Earlier ratio (o200k) | One-request ratio | With shared provider source |
| --- | ---: | ---: | ---: |
| combine-and-policy | 1.198 | 0.662 | 0.662 |
| retained-reader | 1.490 | 0.761 | 0.827 |
| nested-owner-helper | 1.401 | 0.725 | 0.845 |

The overall median is still **1.244 / 1.242**, above a plain source read. All six
small scalar sources lose to metadata overhead. The six policy/helper selections
use fewer retrieval tokens, but this does not establish equivalent agent success,
complete task cost or a Surface/Core win. Use the query when resolved private
contracts or a bounded part of a larger module is useful; a plain source read
remains the better measured control for these tiny modules.

```sh
.venv/bin/python surface/authoring/context_cost.py --lake /path/to/pinned/lake \
  --dependencies --report /tmp/vive-context-dependencies.json
```
