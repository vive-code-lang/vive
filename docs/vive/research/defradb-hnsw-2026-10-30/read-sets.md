# HNSW read sets and stage/publication

**Disposition:** the9c49 guards can omit a newly created or changed-epoch private graph. In the maintained paths mapped here, that omission is paired with a live asynchronous build starting at watermark zero, not publication of a completed build whose nodes were silently lost. No concrete normal-path lost-graph counterexample was established. This is source reasoning, not a runtime or parity result; private graph bytes/shape are not preserved by the skip.

Exact commit `9c49ce36a9ec49fdcc78287e370281876333eb22`, tree `8ca5c16085ec12f6f2e65370a38a8f89345d85f6`, direct parent `e7cc7bdda27b1dec7253d2810ae66a20b0e22464`. Reads used Git objects in `/root/code/vive-low-level`; all line pointers below are at9c49. Server paths are under `ports/defradb/natural_rest_server/`; graph.cc is under `ports/defradb/natural_hnsw/`. The supplied filesystem snapshot was not independently matched by this child.

## Read-set lifecycle

| Step | Exact source | Effect |
|---|---|---|
| Copy definitions | indexes.c1057–1088; catalog_tx.c182–191 | Deep-copy definitions while clearing graph, graph_versions and graph_reads. |
| Pin transaction | document_tx.c93–126 | Pin the journal and known graph sidecar descriptors/extents. For writable snapshots only, enumerate every HNSW definition existing at begin and allocate its read set. Later-created indexes are not added to this enumeration. |
| Attach tracking | hnsw_receiver.c35–44,238–278,320–323 | Normal graph opens attach the index's tracking pointers. Reset/backfill construction attaches at the end unless retiring all. |
| Accumulate | graph.cc82–117,291–324 | Reads record visited keys and begin version. Flush unions changed keys into reads.written and clears the graph's transient set; the transaction's written union remains until close. Untracked graphs can still persist their store. |
| Replace definitions | indexes.c1629–1655 | Same ID/kind/effective epoch moves graph/read-set/version pointers and nulls the old fields. Epoch mismatch prevents transfer. Old reads move to before_change by ID, then prior definitions are freed. |
| Preserve initial state | document_tx.c193–207,624–631 | before_change is a one-time definition copy; removed read-set ownership is moved there. It is a conflict baseline, not a graph-publication source. |
| Validate and close | document_tx.c914–930,244–262; indexes.c919–928; registry.c37–43 | Check current and before_change read sets. Collection disposal closes both sets; read-set close drops its version reference (graph.cc299–319). Snapshot cleanup removes private files including ones created after begin (document_tx.c169–183). |

schema_versions_activate first checks stage_indexes(owner,NULL), then transfers graph state into the selected definitions before freeing the old array (schema_versions.c468–484). That is new relative to the parent. The parent ordinary-patch installer transferred by ID/kind without the new epoch guard; the parent activation did not perform the new transfer call.

## What staging and publication actually select

hnsw_receiver.c435–468 iterates the **live** definitions, finds the snapshot definition by ID, and skips when the snapshot graph or read-set pointer is absent or the effective epochs differ (442). Eligible graphs are staged from the live backing, synchronized to replacement primary IDs, and updated from the snapshot's written-key set. Their graph and marker are durable before the canonical journal decision. Recovery installs them only when the candidate marker matches the journal that committed (398–413). Post-publication uses the same selection guard, records version changes and closes the live cached graph (471–480).

This guard is necessary for this delta-publish routine: graph.cc390–405 dereferences snapshot->reads and enumerates its written keys. A nonnull graph alone does not establish that prerequisite. The parent only tested graph presence at these two sites. No producer crash evidence was used for this conclusion.

## Concrete reachable skip, and why it is rebuilt

1. Begin a writable transaction, then create a HNSW index, or apply a lens that selects a new physical epoch. Pinning has not allocated a read set for that new definition/epoch. New HNSW creation sets asynchronous=true/build_status=1 (hnsw_receiver.c295–301). A lens rebuild now applies to HNSW too and sets its new epoch, build_status=1 and watermark=0 (indexes.c1543–1558).
2. A document write can open and flush the new private graph while its graph_reads remains NULL: scalar_index.c1690–1718 calls hnsw_receiver.c359–385, whose building path uses open_build and flushes the graph. This is a real graph-presence-without-read-set path.
3. Commit appends the private canonical rows, assigns graph_snapshot, records a conditional catalog decision, and only applies that catalog after the document stage finishes (document_tx.c787–805; catalog_drop.c289–348). At graph staging, a new ID is absent from the old live set or the new epoch/read-set guard skips it. Closing the snapshot later discards the private derived graph files.
4. Catalog replay recreates a newly requested HNSW as a pending build (catalog_drop.c166–169→hnsw_receiver.c295–301). A lens image replay explicitly calls start_lens_builds(false), preserving the new epoch while resetting status1/watermark0 before installation (indexes.c1658–1676). It does not publish a private worker's completed watermark or mark the omitted graph ready.
5. The maintained server worker traverses the live registry, opens the canonical epoch graph, reads canonical birth pages, flushes the graph, then advances status/watermark and persists progress (scalar_index.c4158–4175; hnsw_receiver.c559–613; indexes.c1682–1684). The server invokes this work on its live application between request turns (server.c4274–4287). Live worker graphs need no private graph_reads to persist. Their status/watermark are stored in the live index catalog (indexes.c1121–1125,1474–1508).

Thus **omitted private graph** is supported by the source; **permanently lost canonical index contents** does not follow. A ready graph whose backing/marker is missing or stale also has open_ready's canonical backfill path (hnsw_receiver.c281–292). These paths do not prove identical private/live graph layout, approximate-search results, crash recovery or upstream parity.

## Boolean return and remaining limits

transfer_graphs ignores the bool from stage_indexes(entry,prior) (indexes.c1644). That is a caller assumption worth retaining in the source contract, but the reviewed transactional entry points already perform a checked initial stage: schema_versions.c471, and schema_patch_apply.c1117–1120→indexes.c1609, before their installs. The subsequent removed-read move has no allocation once before_change exists. I did not establish a missing-prestage maintained caller or a reachable read-loss counterexample from that ignored return. Direct live image replay normally has no snapshot. Do not label the ignored return itself a demonstrated9c49 loss regression.

Keep the epoch and read-set guards together with the pending-build/replay lifecycle. Reusing a fresh private graph instead would need a deliberate whole-graph installation or independently registered delta; merely removing the guard would violate the publisher's read-set precondition. No source correction is demanded by the main skip path identified here.

The independent crash/lifetime lane, legacy-store repair, producer responses, programs/builds/checkers, GDB, runtime tests, replay and archive work were outside this review. No source hashes or custom integrity checks were made. No claim is made that all possible callers or every failure/recovery path were exhaustively proved.
