# DefraDB application studies

Choose the operation you want to observe. The [DefraDB port guide](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/README.md) describes which operations Vive implements. The application studies exercise the programs in the table. For an isolated native operation, start with `./benchmarks/bench list --area defradb`.

| Question | Study | What the result describes |
| --- | --- | --- |
| How does a generated policy affect a query node? | [Query node](query_node_linker/README.md) | Fresh and initialized Rust nodes with handwritten or generated policies. |
| Does creating an index change how a persisted row is found? | [Index materialization](#create-and-reopen-an-index) | One index-creation request over 65 documents and separate query checks across a restart. |
| Is one worker per descending string key worthwhile? | [Descending keys](descending_keys/README.md) | Complete per-field encoding on public music metadata and DefraDB writer labels; no server or storage engine timing. |
| Can the stock and substituted servers replicate each other's writes? | [HTTP replication](rust76_replication/README.md) | A functional check of the four writer/replica pairings. |
| Does an acknowledged document update survive a process kill? | [Durable patches](#patch-a-document-and-reopen-the-store) | One loopback PATCH at a time and a separate run of the framed journal client. |

Run commands from the Vive repository root. List the maintained studies with `./benchmarks/bench study --area defradb`. Pass options after `--`, for example `./benchmarks/bench study defradb-index-materialization -- --help`. [Suite guide](../../README.md)

## Create and reopen an index

The index and replication studies share a build of two Rust DefraDB CLIs at `76e33a06`. One is stock and the other contains five policy substitutions from Vive `c76bca19`. The [replication build instructions](rust76_replication/README.md#build-and-run) cover prerequisites and source pins. Use the same `--cache` for both studies to build the programs once.

```sh
./benchmarks/bench study defradb-index-materialization -- \
  --cache /tmp/vive-rust76-replication --artifacts /tmp/vive-index
```

Each sample starts with a copy of a closed, unindexed store. The study checks the row at rank 32 and confirms that the initial query has zero index fetches. It creates `by_rank`, checks the same row and positive `indexFetches`, then reopens the database and repeats those checks. There are three copies per program by default. To use supplied binaries, pass `--original /path/to/defra` for the stock program alone or add `--candidate /path/to/substituted-defra` for a comparison.

In `/tmp/vive-index/report.json`, `result.observations[].create_index_request_ns` measures the request through response decoding. The report also records server CPU ticks and their frequency, closed store bytes, and fetch counts on either side of the restart. The query and reopen checks happen outside the creation clock. [Driver](index_materialization.py) · [Store lifecycle](storage.py)

## Patch a document and reopen the store

For the Vive service alone, use Linux, the built [Core exporter](../../../core/README.md) and Clang. This runs the configured HTTP and batch fixtures. A supplied `--go` CLI adds the directory fixture. On other hosts, the driver reads the archived document corpus unless you supply a runnable `--rest-build`. Check `result.source` in the result to see which path ran. [Service build and examples](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/natural_rest_server/README.md)

```sh
(cd core && lake build nativeC)
work=$(mktemp -d)
./benchmarks/bench inputs defradb
./benchmarks/bench study defradb-natural-rest -- --core core --artifacts "$work"
```

For the three-server timing comparison on Linux, keep the build in `$work/natural` from the preceding command. Prepare a Go checkout at `a19570c8200a4e4d98fb572183157e828379cb98` and a Rust checkout at `76e33a06a85d4e5108a59f2aac92070df70e51de` with their respective toolchains. Substitute the checkout paths below. The driver builds Go with a source overlay that enables synchronous Badger writes. Rust uses immediate durability.

```sh
(cd /path/to/pinned-rust && cargo build --locked --release -p cli --bin defra)
./benchmarks/bench study defradb-natural-rest -- --rest-build "$work/natural" \
  --patch-baselines /path/to/pinned-go /path/to/pinned-rust/target/release/defra \
  --samples 6 --calls 64 --artifacts "$work/patches"
```

Each server creates the same document and alternates its `age` between −25 and 29. Read `result.runs[].patch_ns` in the result for the elapsed time of each acknowledged PATCH, including a fresh HTTP connection. After a forced kill and restart, the study reads the last acknowledged value. The `result.journal` rows time a whole Vive client process, including seeding, pipelined writes and a final read, with and without group commit. The comparison covers one document and one field. [Driver](durable_patches.py) · [Recorded experiment](../../results/2026-11-05-defradb-ordering-durability/README.md#durable-patches)

## Find a historical study

Search with `./benchmarks/bench coverage QUERY --details` and follow the source revision attached to the result. The earlier guide covers ordering, storage, allocation and deployment experiments, including the distinction between embedded open time and process startup. [Retained study index](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/defradb/README.md) · [Original launcher and evidence](../../README.md#historical-performance-evidence)

## Rebuild the four cloned-document arms

The historical FIFO study compared four Rust application builds on stored backward queries. A separate component study copied and drained owned documents through the corresponding queue implementations. Use the recorded toolchains and inputs for each clock. [Build recipe](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/defradb/README.md#rebuild-the-four-cloned-document-arms) · [Source provenance](fifo_source/README.md)

### Reuse the linked query controls

The earlier ordering and FIFO studies recorded both source-build costs and runs on already built products. Their launcher selectors belong to the [original suite](../../README.md#historical-performance-evidence). [Prepared-product recipes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/defradb/README.md#reuse-the-linked-query-controls) · [Measured runs](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/defradb/prepared-query-products.json.gz)
