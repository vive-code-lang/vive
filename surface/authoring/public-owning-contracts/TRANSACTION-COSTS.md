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

## Retained edit screen

Counter `3c71bba41` reads the normalized report and 58-byte body from
[the retained edit gate](../../../docs/research/results/owning-return-edits-linux-20261116.json),
whose execution revision is `9055fec62`. These are counts of supplied retained
text, not a fresh language run or the original host-path tokenization.

| Recorded CLI phase | Commands | cl100k_base tokens | o200k_base tokens |
| --- | ---: | ---: | ---: |
| API | 4 | 812 | 828 |
| Edit inspection | 2 | 1,565 | 1,578 |
| Refused stale applies | 2 | 346 | 346 |
| Successful apply | 1 | 314 | 314 |
| Known public proxy subtotal | 9 | 3,037 | 3,066 |

The retained body contributes 17 tokens on each of three applies, including both
refusals. Request-argv proxies contribute 916/907 tokens; captured reply text
contributes 2,070/2,108. The separate 28-command harness proxy is 45,173/45,181,
including emitted C. It is not added to the public subtotal as supposed agent
wire, nor treated as free. The real agent visibility and framing were not captured.

Normal and optimized Python produce identical totals. Omitting explicit body
evidence leaves three attachments unknown and reduces the *known* subtotal by
51 tokens. The first control failed because the original counter followed a
recorded path into a surviving temporary file. The correction reads only explicit
`--body` evidence; argv text has no filesystem authority. First and corrected
receipts remain separate.

Inspection accounts for about half of this selected public proxy. That does not
establish a formatter bottleneck: this qualification deliberately repeats API and
freshness checks, and actual task setup, conversation and Core editor parity are
unobserved. Preserve existing formats and defaults. Next capture a bounded real
authoring transaction with its setup, request/reply framing, failures and repairs,
and qualify a comparable Core edit path before claiming a whole-task ratio.

[Retained first/corrected cost receipts and restoration](../../../docs/research/results/owning-edit-cost-proxy-20261116.json)
preserve this screen separately from its original language/runtime qualification.
