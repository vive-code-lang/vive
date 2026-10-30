# HNSW old graph lifetime and preserved crash review

Read-only review, 2026-10-30. Candidate Git `9c49ce36a9ec49fdcc78287e370281876333eb22`, tree `8ca5c16085ec12f6f2e65370a38a8f89345d85f6`; direct parent `e7cc7bdda27b1dec7253d2810ae66a20b0e22464`. Source root: `/tmp/porter-daybreak-integrated-service/hnsw-lens-epochs-clang-issue/source/ports/defradb`. Line references below are relative to that root. Git identity was read from `/root/code/vive-low-level`. No subject execution, replay, debugger invocation, build, static checker, source modification or archive extraction was performed.

## Result

The reviewed candidate sweep unlinks old graph names; it does not close graph descriptors or free graph/index objects. Snapshots with a graph present at begin pin its descriptor before the sweep and can materialize their private graph later from that descriptor. I found no demonstrated graph use-after-free or descriptor invalidation caused by this sweep in the reviewed ownership paths. This is a source conclusion, not a native acceptance result or an inference from response totals.

The preserved e7cc SIGSEGV predates the sweep: `sweep_old_graphs` was introduced by 9c49. Its stack instead reaches graph publication during transaction commit. A null snapshot readset is a concrete source-level candidate cause, but saved GDB evidence lacks arguments/locals and cannot establish the exact faulting dereference. The new guards and graph/readset transfer address that candidate path; this review does not claim they establish complete repair.

## Names, descriptors and objects have separate lifetimes

| Resource | Retention and release |
| --- | --- |
| Old live pathname | `natural_rest_server/hnsw_receiver.c:56` `sweep_old_graphs` scans only the selected store basename/index prefix, accepts a nonzero epoch lower than the current epoch, and removes only the exact graph or `.journal` suffix. `unlinkat` is at line 77; directory fsync/close follows. Closing this directory stream is not closing a graph descriptor. |
| Pinned snapshot graph file | `document_tx.c:63` `pin_file` opens and captures length; `snapshot_sidecars` at line 93 pins each `.hnsw-ID-EPOCH` graph at line 102. `document_snapshot_pin:110` does this at transaction begin, before the first query, including readonly snapshots. The retained descriptor names the old inode after unlink. |
| Lazy private snapshot | `document_snapshot_open:214` copies the pinned descriptor with `materialize:158` / `sendfile` into the transaction's private store basename. It does not reopen the swept live graph pathname. An already-current generation marker is retained as index/epoch metadata and recreated at lines 227–229, rather than depending on the marker pathname surviving. |
| Graph object and its own descriptor | `natural_hnsw/graph.cc:118` owns `hnsw::Store`; `store.hh:40` owns its implementation through `unique_ptr`. `store.cc:150` has a distinct RAII `File`; `File::~File:99` closes its descriptor. `rest_hnsw_graph_close`, `graph.cc:456`, deletes the object. `Store::get:369` reads existing locations using the owned FD at line 378, not by reopening the pathname. |
| Snapshot and index teardown | `document_snapshot_close:244` removes private snapshot names, closes pinned sidecar FDs at lines 248–250 and journal FD at 257, and releases before-change/readset state. `registry_free_collection`, `registry.c:37`, then calls `rest_indexes_free`. `indexes.c:919` `release_index` deletes its graph before closing its readset and versions; `rest_indexes_free:998` releases the array. These are separate operations from sweep. |

`rest_indexes_copy`, `indexes.c:1057`, explicitly clears graph, graph_versions and graph_reads at lines 1075–1077. `catalog_begin`, `catalog_tx.c:182`, makes that index copy and then pins the snapshot at line 191. Thus old readers do not borrow the live index's graph object. Each materialized snapshot gets a private store basename; the live store's sweep prefix does not match that private basename.

Pinning allows an absent optional sidecar (`pin_file:65`), in which case no graph FD is retained. The retained-FD argument applies to files present at pin; it does not establish the missing-sidecar/backfill behavior. Snapshot teardown unlinks its private graph pathname before deleting the graph object, but `Store::~Store`, `store.cc:323`, is defaulted and does not flush or reopen that pathname during destruction.

The candidate closes the current index graph before reopening a build (`rest_hnsw_build_step`, `hnsw_receiver.c:559`, especially line 563), then flushes and publishes the new graph generation before sweep at lines 606–607. This is explicit graph release at a different call site, not an effect of unlink. Backfill likewise deletes the replaced owned graph only after the replacement is ready, at lines 272–276.

## Readset/version object retention

`natural_hnsw/graph.cc:291` `rest_hnsw_reads_begin` retains its live versions object by reference count. `rest_hnsw_versions_close:306` marks it dropped and releases the index owner's reference; it survives while readers retain references. `rest_hnsw_reads_close:299` drops the reader reference. A dropped owner can therefore be reported as a conflict without dereferencing freed versions storage.

Graph tracking itself is a borrow: `rest_hnsw_graph_track:321` assigns raw versions/readset pointers and does not retain either. The relevant safety mechanism is ownership/teardown order and moving all three handles together, not automatic retention by the graph. `rest_indexes_transfer_graphs`, `indexes.c:1629`, moves graph/readset/versions together for matching epochs (lines 1636–1639); different-epoch old readsets are staged into the snapshot's before-change state at 1644. `schema_versions_activate`, `schema_versions.c:482`, now invokes that transfer before freeing the owner's old indexes at 483. Detailed readset/stage semantics belong to the parallel review.

One precise limitation: retaining an FD preserves read access, not the ability to flush through an unlinked pathname. `Store::flush`, `store.cc:393`, stats the path and checks inode/device/observed size at 394; an unlinked path produces an I/O exception, caught as failure by the graph wrapper. This is a possible operation failure if someone writes an old unlinked graph, not a graph-memory use-after-free. I did not establish such a live application path in this review. The private snapshot paths and epoch checks matter here.

## Preserved crash: observations and inference

Evidence root `/tmp/porter-hnsw-migration-selection`:

- `gdb/receipt.json` identifies e7cc, PID 1182596, port 40975 and the exact historical GDB/server argv. `gdb/gdb.log` records SIGSEGV in `rest_hnsw_graph_publish`, then `rest_hnsw_stage_changes` → `rest_scalar_stage_end` → `publish_transaction` → `document_tx_commit` → `catalog_control` → `finish_request` → `main`. The receipt's `gdb: 0` is the debugger command status; it does not mean the service succeeded.
- The separate normal invocation `ranked/runs/e7cc-default-normal/select-old/{launch.json,process.json}` identifies PID 1099324, port 43085 and service exit `-11`. This is not the GDB process.
- Both switching-phase `http.jsonl` files contain eight completed 200 responses. Their last completed row is `outside-index`, GET `/api/v1/collections/Echo/indexes` outside the transaction. The earlier rows include opening txid 1, switching the selected version, and held transaction reads/ranking/execution. This count describes those two phase logs; it does not replace producer counts from preceding ranked phases.
- In each `cases/commit`, the two 20-byte gzip files decompress to empty data and no completed row/body exists. Together with the commit stack and the `CATALOG_COMMIT` branch calling `document_tx_commit` at `server.c:2977`, this strongly identifies a pending commit. The compact records do not independently preserve the exact failed request URI/headers or faulting pointer.

The unchanged `natural_hnsw/graph.cc:392` iterates `snapshot->reads->written` without a null check. The e7cc `rest_hnsw_stage_changes` gate accepted a copy with a graph, without requiring a readset. Selection constructed fresh index metadata and freed old index state. A subsequent graph open can therefore track a null readset and reach that dereference. This is an exact source-level failure path consistent with the stack, not a pointer value observed by GDB. In 9c49, the stage/publication gates at `hnsw_receiver.c:442` and 476 additionally require `copy->graph_reads` and matching epochs; the selection transfer was also added. `graph.cc` and `store.cc` themselves are unchanged between these commits.

No evidence here attributes e7cc's crash to file unlink, FD closure or `sweep_old_graphs`. No native replay of 9c49 was performed, and no safety claim is drawn from a 317-response summary.
