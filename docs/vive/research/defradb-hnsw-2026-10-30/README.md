# HNSW graph epochs and resource custody

The reviewed `9c49ce36a9ec49fdcc78287e370281876333eb22` paths preserve old-reader lifetimes and intentionally rebuild new or changed-epoch indexes from canonical rows. I found no reachable normal-path lost-graph counterexample in the mapped stage/publication flow. This is a read-only source and preserved-evidence review, not native repair acceptance or an inference from the reported HTTP response totals.

The source is tree `8ca5c16085ec12f6f2e65370a38a8f89345d85f6`, directly after the crashing `e7cc7bdda27b1dec7253d2810ae66a20b0e22464`. Root matched all four supplied server source files to that Git revision using standalone Git diffs. Independent passes traced the read-set/publication flow and descriptor/crash evidence. No program, build, debugger, static checker, replay or live process ran.

## Original crash and revised publication

The preserved e7cc backtrace stops in `rest_hnsw_graph_publish` during transaction commit. That publisher iterates `snapshot->reads->written`; the old caller admitted a graph without requiring its read set. A fresh definition can open and persist an untracked graph. This is a concrete source failure path consistent with the stack. The saved debugger has no pointer arguments, locals or source-line PC, so it does not prove the exact dereference. The e7cc crash predates `sweep_old_graphs` entirely.

At 9c49, the stage and publication guards require both a graph and read set, plus the matching physical epoch (`hnsw_receiver.c:442,476`). Same-ID/kind/epoch replacement moves graph, read set and version ownership together. Changed epochs retain old reads in the snapshot's before-change conflict baseline before releasing the old definitions (`indexes.c:1629–1644`; `document_tx.c:193–207,914–930`). These conditions address the source-consistent null-read-set path; complete native repair is outside this review.

## The skipped graph is a derived private artifact

The skip is reachable: snapshot begin allocates read sets only for HNSW definitions present then. A later-created index or changed epoch can acquire and flush a private graph without a read set. Staging iterates the live definitions and omits that graph when its read set is absent or epoch differs.

The mapped commit flow pairs this omission with a fresh live build:

1. New HNSW creation starts with `build_status=1`; lens rebuilds set status 1 and watermark 0.
2. The document journal stage finishes before conditional catalog replay applies the new index definitions.
3. New-index replay creates a pending asynchronous build. Lens-image replay calls `start_lens_builds(false)`, preserving the epoch while resetting status 1/watermark 0.
4. The live worker reads canonical birth pages and flushes the canonical epoch graph before advancing and persisting its watermark/status.

Private graph bytes can therefore be discarded without publishing their completed build state. This source argument does not establish identical graph shape, approximate-search answers, all recovery paths or upstream parity. Keep the read-set/epoch gates coupled to the pending-build replay behavior. Removing the read-set gate would violate the delta publisher's precondition; reusing private graph bytes would require deliberate whole-graph installation or a registered delta.

The ignored Boolean from `document_snapshot_stage_indexes(entry,prior)` was considered. The mapped activation and patch paths already check initial staging before installation; the subsequent read-set move allocates nothing once that baseline exists. No missing-prestage maintained caller was established, so this review does not label the discarded return a demonstrated defect.

## Descriptor lifetime is separate from pathname lifetime

`sweep_old_graphs` unlinks older graph and marker names; it does not close graph FDs or free graph/index objects. Graph files present when a snapshot begins have pinned descriptors and are later copied into private snapshot paths by FD. Those descriptors retain their old inodes after unlink. Optional absent files acquire no such pin; their backfill behavior needs its separate source path.

Index copies clear graph pointers, so they do not borrow the live index's graph object. Store owns its own file descriptor. Index teardown closes the graph before its read set and version owner; read sets retain version storage by reference count. No sweep-caused graph/FD use-after-free was found in these ownership paths.

An open FD does not preserve every operation on its old pathname. Store flushing checks that pathname and can fail after unlink. No reachable write-through-swept-path case was established here; this is an operation boundary, not evidence of memory invalidation. The saved service exit -11 and debugger command exit0 also remain distinct observations.

## Language implications

The library needs distinct states for a tracked transactional graph and an untracked asynchronous build. A delta publisher should accept the former; a commit that discards the latter must retain a pending rebuild obligation. Private constructors and linear resource transitions can express that protocol without transaction- or HNSW-specific compiler rules. Matching runtime index/epoch values, registering complete read/write sets and preserving the rebuild/recovery law remain library responsibilities.

The compiler's generic contribution is custody: move the graph/read-set/version bundle together, preserve loans, enforce surviving values on ordinary exits and prevent dropping an unsettled obligation. The provider still owns FD behavior, persistence and foreign-call contracts. A readable pinned file and a writable pathname-backed store are different capabilities. This is a design implication of the review, not a newly implemented Graph API or a proof of foreign code.

The earlier joined-worker receiver separately demonstrates retained parent views, not borrowed view capture or an owning Rust-host ABI. These layers should remain explicit when choosing the first database port boundary.

Detailed source maps and evidence limits are in the accompanying read-set and file-lifetime reports. The separate legacy-store repair was outside this review.
