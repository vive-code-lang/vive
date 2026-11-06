# Count the payload before choosing delivery

The [preregistered screen](../../../../../surface/tests/context/focused-delivery/SCREEN.md)
counts all 44 original successful refreshed replies. Normal and optimized
calculator runs produce identical per-observation counts and totals. Neither
executes a compiler, worker or native query.

For the 22 observations from the normal worker dataset:

| Independently serialized component | cl100k_base | o200k_base | UTF-8 bytes |
| --- | ---: | ---: | ---: |
| Complete original reply | 59,780 | 60,901 | 201,464 |
| Complete dependencies alone | 41,349 | 42,240 | 125,808 |
| Original facts alone | 8,277 | 8,233 | 28,928 |
| Existing compact facts alone | 4,029 | 4,019 | 14,026 |
| Remaining metadata alone | 10,098 | 10,340 | 46,222 |

These token counts are **not additive**. Components are not complete replacement
replies. The diagnostic supports investigating delivery of repeated dependencies
with exact receipt inspection, while reusing the existing facts codec. It proves
no task savings, Core advantage or minimum 2× result. Full-worker framing and
all admission/freshness gates remain unchanged.

[Exact pins, both datasets and limits](../focused-delivery-screen-summary.json)
include the tokenizer version/settings, all per-observation identities and
verified private-release restore. Downloaded JSON/aggregate inspection passes;
this is not a fresh tokenizer calculation or worker/native replay.

```sh
python3 scripts/artifacts.py restore installed-refresh focused-delivery-screen --from release
```

Teaching, schemas, receipt retrieval, verification, failures and repairs still
need complete-task measurement against equally focused Core and full-source
controls. The separately frozen six-edit behavior packet remains unrun.
