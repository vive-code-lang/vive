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

This is one development operation. It does not measure complete lifecycle
composition, teaching, tool/context traffic, repairs, failures or model usage.
It cannot establish the minimum held-out source or whole-agent gate, even if the
isolated declaration is much shorter. See [the target](../../TOKENS.md) and
[independent receiver](../../tests/operations/split/README.md).
