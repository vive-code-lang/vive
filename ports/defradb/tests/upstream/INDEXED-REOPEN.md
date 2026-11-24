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

## Run one engine

Use [the replay runner](indexed_reopen_stock.py) with each candidate binary
and a new output directory. Supply its full source commit, declared source
state and any build flags. For example, with the Go binary and its revision
already assigned to shell variables:

```sh
python3 ports/defradb/tests/upstream/indexed_reopen_stock.py "$go_binary" \
  --engine go --source-revision "$go_revision" --source-state clean \
  --output "$replay_dir/go"
```

Repeat with `--engine rust` and a separate output directory. The runner uses
Badger for Go and Regolith for Rust. It records the binary digest, raw JSON
responses, CLI outputs and server exits in `report.json`, with separate
server logs for each lifetime. Source identity is declared by the caller.
The planner counter supports the observation of indexed work. In a fresh
collection, the index list identifies `by_label` as the only available index.

An engine-specific `--posting-observer PROGRAM` receives the binary and
store paths after each of the first two clean shutdowns. It must observe the
actual store and emit a JSON object with `index` set to `by_label` and
`active` as an array of objects with string `label` and `id` fields. Its
stdout and stderr are retained. Exit 0 means all runner observations were
present and matched, exit 2 means at least one observation is still
unqualified, and exit 1 means the replay failed.

For the Go development fixture, pass
`--posting-observer ports/defradb/tests/upstream/go_index_postings.py`.
The observer reopens a disposable copy of the closed Badger data directory
and calls `client dump` on that copy. It records the server's JSON dump and
the subprocess exits. Go's JSON logger replaces non-UTF-8 key bytes. The
observer therefore requires one active collection with short ID 1 and just
one ascending, non-unique `by_label` index with ID 1. It reads the label and
document ID from the resulting posting keys. The dump enumerates the
current keyspace after opening the copy. Physical tombstones and retained
versions are outside this method's visibility.

## Development replay

The local Go executable reported revision
`e1f4d8d1809067e16cc4596fab61b59fbe43a253` with `vcs.modified=true`.
The three server processes exited 0. The replay observed the expected
document IDs and rows, 0 index fetches before creation, and 1 fetch for
each of four indexed lookups across the three lifetimes. Without a posting
observer, the runner exited 2. The offline Go `server-dump` probe exited 1
with an invalid value-log size error. The snapshot observer supplied both
posting sets, and the full development replay exited 0. The first dump had
only the `before` posting. The second had only the `after` and `other`
postings with the expected IDs. Both snapshot nodes and both dump commands
exited 0. The Rust path was checked against source and awaits a binary run.
The stock pins, posting-observer qualification and oracle remain proposed
under issue #25.

[Rust cross-open fixture](storage_reopen.py) |
[Index explain fixture](indexed_like.py) |
[Bounded Vive service](../../natural_rest_server/README.md) |
[Joint oracle decision](https://github.com/vive-code-lang/vive/issues/25)
