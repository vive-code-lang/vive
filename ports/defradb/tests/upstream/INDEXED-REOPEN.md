# Stock indexed reopen comparison for issue #25

Run the same logical history on each approved stock binary in its own clean
store. Keep three lifetimes for each engine. Name the two IDs `original` and
`inserted` within that run. The original ID must persist through the update
and both reopens. Each engine supplies its own literal IDs for the receipt.

| Stage | Expected observation | Existing Rust cross-open fixture |
| --- | --- | --- |
| First start | Create `Entries { seq: Int, label: String }` and insert `(1, "before")`. Lookup finds `original` before any index exists. | Creates the collection and document. Add the pre-index lookup and plan capture to the stock comparison. |
| Create `by_label` | The same lookup finds `original` and uses the index. | Checks positive `scanNode.indexFetches`. Capture the selected index identity as well as the counter. |
| First shutdown | One active posting for `before -> original`. | Observes a rendered Regolith key. The collection ID 240 and its key bytes belong to this storage-format fixture. |
| First reopen | Read back `original`, update its label to `after`, then create `(2, "other")` with a distinct ID. | Checks the indexed read and full mutation rows. |
| Second shutdown | Active postings are `after -> original` and `other -> inserted`. The old posting is inactive. | Compares the rendered key set before and after the update. A stock engine observer can report a removed key, inactive version or tombstone according to that engine's storage contract. |
| Final reopen | Lookup of `before` returns no rows. The other lookups return the exact current rows. Ordering by `seq ASC` gives `original` followed by `inserted`. | Checks all three lookup results, positive indexed work and ordered rows. |

Capture raw query responses, the pre-index and post-index execution plans,
the posting observations at both shutdowns, and each process start and exit.
For Go and Rust, document how the observed planner fields and posting reader
support the same logical assertion. Missing plan or posting evidence leaves
that assertion unqualified. Retain the selected source pin, executable digest,
build flags and store configuration with each run.

The Rust experiment deliberately cross-opens the same Regolith store with
stock and ported binaries in both orders. Preserve it as a separate
storage-format control. The bounded Vive document service can exercise
schema creation, stable document IDs and reopened document reads. Its index
comparison needs a secondary-index route and an indexed predicate, or the
Rust-hosted port as the first application target.

The stock pins, posting observers and oracle remain proposed under issue #25.
The table maps maintained source and expected observations. Stock comparison
execution is pending.

[Rust cross-open fixture](storage_reopen.py) |
[Index explain fixture](indexed_like.py) |
[Bounded Vive service](../../natural_rest_server/README.md) |
[Joint oracle decision](https://github.com/vive-code-lang/vive/issues/25)
