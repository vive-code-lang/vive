# Private operation source accounting

`count.py` compares the whole-operation Surface declaration with the stronger
literal Core control supplied by Core review. It requires a clean, committed
**actual Surface** receiver report and the retained literal Core report. Internal
plan emission, dirty preflights and source-admission-only results cannot qualify.
Both finite observation sets must agree before the tool writes any result.

```sh
.venv/bin/python surface/authoring/operations/count.py \
  --surface-report /path/to/committed-surface-receiver.json \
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
