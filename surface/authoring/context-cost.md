# Selected context: measure the whole exchange

Use the [editing guide](../EDITING.md) to request checked context for a
function. The three studies below compare the token cost of that exchange
with reading the complete source at their respective revisions.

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

The commands below count the fixtures in your checkout. From the repository
root, build the Surface compiler with `./dev build surfaceCompiler`, install
`surface/authoring/requirements.txt` in `.venv` and supply the absolute
path to Lake from the [Core toolchain](../../core/lean-toolchain). Compare
the reports at the same revision when assessing the cost of a format.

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

## Checked-source format follow-up

The [frozen seventeen-task corpus](../tests/context/README.md) retains all twelve
prior selections and adds three modular clients and the two lexical-regression
roots. The [new report](../../docs/spec/results/surface-context-formats.json)
uses committed counting inputs at `cef2ef14`, actual checked Core declaration
queries for resource providers, and exact snapshot reconstruction for every task.
It does not rerun native behavior. Earlier reports retain their own request forms
and source revisions; compare formats within this new report.

| Selection | Auto format | Auto / plain source, cl100k | Auto / plain source, o200k |
| --- | --- | ---: | ---: |
| triangle | source | 1.631 | 1.631 |
| difference | source | 1.976 | 1.976 |
| clamp | source | 1.759 | 1.769 |
| implication | source | 2.078 | 2.078 |
| tariff | source | 1.680 | 1.680 |
| compose | source | 1.835 | 1.835 |
| policy-join | structured | 0.491 | 0.491 |
| event-project | structured | 0.408 | 0.405 |
| combine-and-policy | structured | 0.668 | 0.668 |
| retained-reader | structured | 0.756 | 0.767 |
| uncertain-observation | structured | 0.623 | 0.631 |
| nested-owner-helper | structured | 0.729 | 0.733 |
| module-1 | source | 1.440 | 1.456 |
| module-2 | source | 1.436 | 1.451 |
| module-8 | source | 1.434 | 1.449 |
| lexical-entry | structured | 0.424 | 0.433 |
| lexical-clean | structured | 0.443 | 0.451 |

Across these exact requests, auto uses **4,754/4,781 tokens**, compared with
4,940/4,951 for structured and 6,210/6,194 for plain source. That is only about
**3.8%/3.4% less than structured** in this selected mix. Its median ratio to plain
source remains **1.434/1.449**; nine of seventeen tasks still lose to the stronger
plain-source control. The large-file selections pull the aggregate below one,
so an aggregate win must not hide the small-file losses. The auto format flag
also adds four request tokens when the reply stays structured.

Keep the option because it preserves checked snapshot information while reducing
some reply sizes. Do not make it the default or claim it solves the minimum 2x
gate. UTF-8 selection has no general token guarantee. Shared provider sources
appear equally in cold totals; provider framing, tool schemas, teaching, intent,
tests, reasoning, repairs and model cache behavior remain outside this diagnostic.

The next substantial language slice is reusable named outcome contracts across
pure modules, with an independent nominal/visibility/constructor corpus before
implementation. Further metadata compression has diminishing benefit here and
must not erase revision, validation or external-provider boundaries.

```sh
.venv/bin/python surface/authoring/context_formats.py --lake /path/to/pinned/lake \
  --report /tmp/vive-context-formats.json
```
