# Private operation source accounting

`count.py` compares the whole-operation Surface declaration with the stronger
literal Core control supplied by Core review. It requires a clean, committed
**actual Surface** receiver report and the retained literal Core report. Internal
plan emission, dirty preflights and source-admission-only results cannot qualify.
Both finite observation sets must agree before the tool writes any result.

To recount the saved operation, run from the repository root with the
[authoring dependencies](../requirements.txt) installed in `.venv` and
both recorded source revisions available in Git. The counter reads the
[saved Surface observations](../../../docs/spec/results/surface-operation-forwarding-runtime.json)
and retrieves source with `git show`. The output contains token counts
for each scope in the table below.

```sh
.venv/bin/python surface/authoring/operations/count.py \
  --surface-report docs/spec/results/surface-operation-forwarding-runtime.json \
  --output /tmp/vive-operation-source-cost.json
```

Files are read from their recorded Git revisions. Shared provider, test forwarder,
driver, observer and oracle must be identical across those revisions. Counts show
the authored client, client plus provider, and receiver source inventory
separately on both pinned tokenizers. Every import and comment stays counted.

The [retained count](../../../docs/spec/results/surface-operation-forwarding-counts.json)
uses the committed Surface receiver at `6e2b1701` and separately qualified
literal Core control at `a0c82ac8`:

| Charged source | Surface / Core, cl100k | Surface / Core, o200k |
| --- | --- | --- |
| Client declaration | 12 / 68 | 12 / 68 |
| Client and shared provider | 1,343 / 1,399 | 1,324 / 1,380 |
| Client, provider and Core receiver helpers | 2,083 / 2,139 | 2,063 / 2,119 |

The client alone is 5.67 times shorter. Including the provider leaves roughly
4% fewer tokens; including the Core receiver helpers leaves roughly 2.6% fewer.
The C observer and JSON oracle are reported separately in the inventory and are
identical for both paths. Neither subtotal represents total agent work.

This is one development operation. It does not measure complete lifecycle
composition, teaching, tool/context traffic, repairs, failures or model usage.
It cannot establish the minimum held-out source or whole-agent gate, even if the
isolated declaration is much shorter. See [the target](../../TOKENS.md) and
[independent receiver](../../tests/operations/split/README.md).

## Explicit-body experiment

`composition_count.py` is a separate screen for the experimental source probe,
not the admitted whole-operation alias above. It requires the probe's clean-source
receiver at `4f4cb2ab` and the shorter independently admitted Core control at
`779c7fc3`. The same six cases, allocation denial and three policy mutants agree.
Both bodies explicitly release backing; removing Core's release actually rejects.

```sh
.venv/bin/python surface/authoring/operations/composition_count.py \
  --output /tmp/vive-operation-body-counts.json
```

| Charged source | Body probe / Core, cl100k | Body probe / Core, o200k |
| --- | --- | --- |
| Client body | 48 / 94 | 48 / 94 |
| Client and provider | 1,379 / 1,425 | 1,360 / 1,406 |
| Client, provider and receiver helpers | 2,077 / 2,122 | 2,057 / 2,102 |

The fragment is about **1.96× smaller**, below even the isolated 2× threshold.
Including the provider leaves roughly 3.2% fewer tokens. The
[record](../../../docs/spec/results/surface-operation-body-counts.json) charges the
two actual forwarders separately and reports the common C observer/JSON oracle.
It excludes teaching, query/context replies, tool envelopes, failures and repairs;
none of these source subtotals is whole-agent cost. Public body admission, complete
lifecycle coverage and the minimum held-out gates remain open.

Next compare direct success-continuation notation against the explicit `ok`/`err`
wrapper. Removing structurally redundant syntax must preserve all branch duties,
refusal policy, source locations and generated Core. Also evaluate operation-scoped
contract cards for both languages rather than assuming an entire provider is free
or always needed in context. The stopped paid authoring cohort remains stopped.

The direct-continuation alternative is now separately qualified at `b2a8c640`.
Run the same counter with `--continuation`; its
[record](../../../docs/spec/results/surface-operation-continuation-counts.json)
uses **43 / 94 tokens** on both encodings, about **2.19×** for the client fragment.
Including the provider gives 1,374/1,425 (cl100k) and 1,355/1,406 (o200k), only
about 3.6% fewer. Including receiver helpers gives 2,072/2,122 and 2,052/2,102.
The explicit-body control remains at 48/94. Both variants emit identical Core
and preserve the frozen observations and refusals.

This exceeds 2× only for one development fragment. It does not establish the
held-out source or whole-agent gate, public body admission or a complete
lifecycle client. Continue required-context and broader composition work; do not
stop at this local ratio or remove safety information to improve it.

The [operation-context screen](CONTEXT.md) now charges complete selected contracts
equally to both clients. Selection removes about 78% of the full JSON query for
one operation, but client-plus-selected-context savings are only about 8%.
Identical checked declarations also survive two behavior-breaking stale-event
mutations. Preserve separate behavior evidence and continue larger client work.

D54 subsequently admits direct continuations through the
[public Surface loader](../../tests/operations/composition/ADMISSION.md), with
fresh source/runtime qualification at `54450d13`. The counts above retain their
original experimental revisions; public admission does not turn them into
whole-agent or held-out measurements.
