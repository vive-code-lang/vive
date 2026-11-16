# Observed tooling transaction proxy

`transaction-costs.py` counts retained command receipts offline. It does not run
Vive, native programs, context formatters or a new benchmark. Use tiktoken 0.12.0
with cached `cl100k_base` and `o200k_base` data; a cache miss refuses fetching.
Only retained normalized receipts are supported, declared explicitly through
`--path-view retained-normalized`. Their exact path bytes count as supplied;
original checkout/private-tool prefixes and historical token counts are not
reconstructed. The caller supplies already-normalized retained inputs.

```sh
.venv/bin/python surface/authoring/public-owning-contracts/transaction-costs.py \
  --revision COMMITTED_COUNTER_REVISION \
  --path-view retained-normalized \
  --receipt relay=/absolute/retained/report.json \
  --body relay=/absolute/retained/relay-body.vive \
  --output /absolute/fresh/transaction-costs.json
```

Repeat `--receipt NAME=PATH` for additional or failed attempts. The optional
`--body` supplies a relocated retained artifact, not an execution-time capture.
One override requires one body-file identity in that receipt. Recorded argv paths
are measured text and are never opened; only explicit `--body` evidence is read.
Its path is not substituted into counted argv, and UTF-8 body bytes retain newlines. Missing attachments
remain unknown; the counter never substitutes a zero-cost body.

The frozen request proxy is compact JSON of each retained normalized argv. Replies
are the captured stdout and stderr strings, including their original rendered
JSON, whitespace and errors. Each apply separately charges its entire retained
body file, including stale attempts; a filename alone is insufficient. Tokens
are summed per part/per occurrence with no deduplication or cache discounts.

These subprocess commands are not a recorded AI conversation or MCP transport.
Their schemas, wrappers, shell quoting, file-creation calls and actual visibility
were not recorded. A retained body matching final inspect output is useful
provenance but cannot prove all historical attachments were identical.

The primary ledger includes API and ordinary edit inspect/apply requests, grouped
by actual phase and status. Qualification setup, emission, generated C, compiler
and native/grant receipts get a separate harness ledger. Their absence from the
primary ledger does not make them free, or establish that an agent read them.
Do not count duplicate top-level report summaries or private fixture sources as
visible messages; no actual fixture-reading request was captured here.

First inspect the measured phases and individual request/reply/error parts.
There is no premise that edit context is large, no new formatter or default,
and no interchangeability claim between source snapshots and revision-bound
edit context. Initial setup/reads, teaching, reasoning, omitted failures and
transport remain missing. Existing Core ordinary-edit parity is open; no fair
Core comparison, minimum2x or whole-agent success claim follows.
