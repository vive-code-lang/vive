# Replay an indexed update across two DefraDB reopens

This probe checks whether a secondary index still points to the right documents after an update and two process restarts. Run the same history on each stock engine in its own clean store. Compare the two histories by the roles `original` and `inserted`. Each engine creates its own literal document IDs, and its original ID must survive the update. The [joint oracle decision](https://github.com/vive-code-lang/vive/issues/25) tracks which inputs and observations qualify for the comparison.

## Run one engine

Start in the Vive repository root with Python 3.11+. Set `binary` to a stock executable, `revision` to its full 40-character source commit, and `source_state` to `clean`, `modified` or `unknown` according to the build. Set `engine` to `go` for Badger or `rust` for Regolith. The runner starts and stops local servers and creates the store in a new output directory. [Replay driver](indexed_reopen_stock.py)

```sh
d=ports/defradb/tests/upstream
work=$(mktemp -d)
python3 "$d/indexed_reopen_stock.py" "$binary" --engine "$engine" \
  --source-revision "$revision" --source-state "$source_state" \
  --posting-observer "$d/${engine}_index_postings.py" --output "$work/$engine"
```

Repeat with the other engine’s executable and source metadata. Supply each build flag with `--build-flag=FLAG` when known. Use `--rust-workers COUNT` only with Rust binaries that accept `--workers`. The runner records the source identity supplied by the caller and measures the executable digest before and after replay.

| Exit status after replay | What to inspect in `report.json` |
| --- | --- |
| 0 (`observed`) | The logical history, indexed work, index catalog and both posting sets matched. |
| 2 (`partial`) | The history completed. Check `indexed_work`, `index_identity` and `active_postings` for an unqualified observation. Omitting `--posting-observer` produces a partial report. |
| 1 (`failed`) | Start with `failure`, then the last request or command and the process exit for that lifetime. |

The runner prints `observed passed passed passed` on success. Its `report.json` retains raw JSON responses, CLI outputs, plan counters, posting observations and server exits. Separate logs cover each lifetime. If the CLI rejects invocation arguments before replay begins, inspect its usage message.

## Read the history

| Lifetime | Queries on the live store | Observation after shutdown |
| --- | --- | --- |
| Create | Create `Entries { seq: Int, label: String }` and insert `(1, "before")`. Look up `original` before and after creating the ascending `by_label` index. | Exactly one active posting, `before → original`. |
| Update | Look up the same `original` after reopen. Change its label to `after`, then insert `(2, "other")` with a distinct ID. | Exactly `after → original` and `other → inserted`. |
| Verify | After the second reopen, `before` has zero matches, the other two labels yield the expected rows, and ordering by `seq ASC` returns `original` followed by `inserted`. | Clean server exit. |

The pre-index lookup must report zero index fetches. Each of four indexed lookups must report a positive count, a successful execution plan and a GraphQL response free of errors. The catalog identifies `by_label` as the only index in this fixture. The plan reports indexed work through a counter, and the catalog supplies the index identity.

The observer receives `BINARY STORE` after each of the first two shutdowns. It emits JSON with `index` set to `by_label` and `active` containing objects with string fields `label` and `id`. Both supplied observers inspect a disposable copy of the closed store. Their dumps expose the active keyspace after reopening the copy. Older versions and physical tombstones are outside the observation.

- The [Go observer](go_index_postings.py) starts a Badger node on the copy and runs `client dump`. The logger replaces non-UTF-8 key bytes, so the observer requires a single collection with short ID 1 and a single non-unique ascending label index with ID 1 before decoding its keys.
- The [Rust observer](rust_index_postings.py) runs `server-dump` on the Regolith copy. It checks the collection and index namespace and resolves each rendered posting suffix through a unique reverse document key. The report preserves the original dump text, whose key rendering can be lossy.

For a storage-format comparison, the [Rust cross-open fixture](storage_reopen.py) reopens the **same** Regolith store with stock and ported Rust binaries in both orders. Its collection ID 240 and rendered key bytes belong to that fixture. The [index explain fixture](indexed_like.py) checks indexed work for a LIKE predicate. The [standalone Vive service](../../natural_rest_server/README.md) has a separate schema and document API.

## Development replay

The archived Go binary reported `e1f4d8d1809067e16cc4596fab61b59fbe43a253` with `vcs.modified=true`. Without a posting observer the run returned 2. An offline `server-dump` failed with an invalid value-log size. With the snapshot observer, the three main server lifetimes, two snapshot nodes and two dump commands exited 0. The replay observed the expected rows, fetch counts of 0 then 1 for each indexed lookup, and the two expected posting sets.

The [Rust v0.20.0 Linux amd64 release](https://github.com/sourcenetwork/defradb.rs/releases/tag/v0.20.0) resolved to `27342659b06960e3a3f86c2c8117aa86755e0198` and its asset matched the release SHA-256. The first probe failed because that binary rejected `--workers`. Omitting the flag and using the Regolith observer gave exit 0 for all three lifetimes and both dumps. The counters and posting sets matched the same logical history as Go. The receipts use engine-specific document IDs.

Restore the [November 24 development receipts](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/defradb-indexed-reopen-development-20261124.tar.gz) from the repository root. The [artifact inventory](../../../../docs/artifacts/inventories/defradb-indexed-reopen-development-20261124.json) covers both runs, failed probes, the comparison by document role and the release checksum. Use the [artifact guide](../../../../docs/artifacts/README.md) for release access and restoration.

```sh
python3 scripts/artifacts.py restore defradb-indexed-reopen-development --from release
```
