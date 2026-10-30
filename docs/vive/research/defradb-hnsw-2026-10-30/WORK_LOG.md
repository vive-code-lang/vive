# HNSW source review work log

# HNSW source review

Read-only review of exact9c49 and crashing parente7cc. The supplied source folder is a frozen export, not a Git checkout. Used the primary repository Git object bank and compared the four requested file images through Git. The initial GDB subdirectory assumption under select-old was wrong; preserved GDB data are at the evidence root gdb/. No subjects, compilers, GDB sessions, tests or live processes ran.

## Read-set pass

# Work log

- Verified both requested Git objects are commits and confirmed9c49's tree and direct parent. Read exact Git source and focused parent diffs; preserved shared refs/index/worktree and the filesystem snapshot.
- Applied existing public contributor instructions plus their current Git delta; read machine-local guidance through a redacting projection and copied none of its private configuration into these artifacts. Parent owns external coordination.
- Traced snapshot read-set allocation, sidecar pins, graph tracking, same-epoch moves, before_change retention, conflict validation and close.
- Traced the publication selector to graph.cc's required read-set written union. Then traced index creation/lens reset, conditional catalog replay and live-worker graph-before-progress persistence to distinguish omitted private derived files from a lost graph.
- Followed actual patch/activation staging callers before assessing the discarded stage bool; did not manufacture an allocation-failure defect without a missing precondition.
- Failed/adjusted approaches: an initial combined broad symbol/diff return was truncated, so narrowed reads to named functions and caller windows. A diff extraction anchored to an assumed hunk coordinate returned no text; replaced it with function-name filtering. Conclusions rely on the subsequently read source, not truncated output.
- Wrote FINDINGS.md and this log only in the owned readset directory. No source edits, builds, programs, tests, compilers/static checkers, GDB, producer raw-result reads, benchmark/timing work, replay, archive, publication or source hashes.
- Finite stopping condition: actionable read-set/stage/publish source disposition and exact pointers returned; separate lifetime and legacy-store lanes remain with their owners.

## Lifetime and preserved crash pass

# Work log

2026-10-30: Accepted parent's read-only old-graph/FD-lifetime and preserved-crash lane. The joined-worker/native task remains closed. All source reads used the frozen snapshot; Git reads used the primary object bank. No `.local` data was exported. No source hashes were created.

Read `indexes.c`, `hnsw_receiver.c`, `schema_versions.c`, `document_tx.c`, and necessary `registry.c`, `catalog_tx.c`, `scalar_index.c`, `server.c`, `natural_hnsw/{graph.cc,store.cc,store.hh}`. Read compact crash launch/process/debugger receipts and switching-phase HTTP/case records. Plain JSON/gzip inspection used this agent's existing venv; it did not run the subject. No physical archive was extracted and no broad response-summary evidence was used.

Source conclusion: sweep unlinks lower-epoch names only; begin-time snapshot descriptors and independent graph objects preserve old-reader file lifetime. Tracking pointers are borrowed; version storage is retained by readsets, with explicit index teardown order. Old FD readability does not imply flush succeeds after its path is unlinked.

Forensics conclusion: e7cc predates sweep. Its saved crash is in graph publication during commit, with no pointer values or source-line PC. Null readset is a source-consistent candidate, not an observed GDB local. Last completed response is outside-index; prepared commit case has no completed response. Candidate guard/transfer changes are a source repair argument, not fresh runtime proof.

Exact closing Git reads (cwd `/root/code/vive-low-level`, shell status 0):

```sh
git show -s --format='%H%n%T%n%P%n%s' 9c49ce36a9ec49fdcc78287e370281876333eb22
git diff --name-only e7cc7bdda27b1dec7253d2810ae66a20b0e22464 9c49ce36a9ec49fdcc78287e370281876333eb22 -- ports/defradb/natural_hnsw/graph.cc ports/defradb/natural_hnsw/store.cc
```

Output: candidate9c49 / tree8ca5 / parente7cc as recorded in FINDINGS; no graph.cc/store.cc diff paths.

Exact closing receipt/source read (cwd frozen `natural_rest_server`, shell status 0):

```sh
sed -n '2970,2983p' server.c
cat /tmp/porter-hnsw-migration-selection/gdb/receipt.json
cat /tmp/porter-hnsw-migration-selection/gdb/gdb.log
```

Earlier reads used `rg`, `nl -ba ... | sed -n ...`, `git show`/`git diff`, and JSON/gzip decoding only. One source-read tool response exceeded its output budget; necessary closing evidence was reread narrowly rather than treating truncated output as evidence. No command built, tested, replayed, benchmarked, inspected live processes, invoked/attached GDB, or changed a shared source file. These two Markdown notes are this lane's only authored files.

## Integration

Root read both source maps and the preserved backtrace. The broad four-file Git diff was truncated, so subsequent reasoning used bounded function/line reads and the exact source maps rather than assuming completeness from that output. Initial hypotheses about lost untracked graphs and the ignored staging Boolean were narrowed after tracing deferred catalog replay, status reset and existing checked prestaging. No defect or native repair claim was inferred from response counts. Source-only findings are ready for Porter and durable Git retention.
