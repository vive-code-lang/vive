# Checking Core behavior

Start here when a Core change affects an observable result, a refusal path, a resource release or the C emitted for a particular program. The fixtures put the input program next to its expected behavior and the runner that observes it. For a timing comparison between revisions, start with the [maintained benchmark suite](../../benchmarks/README.md).

## Compare the interpreter and a native program

From the repository root, with Python 3.11+, the [pinned Lean toolchain](../README.md#try-it) and Clang installed, run

```sh
./dev build vive nativeC
cd core
CC=clang python3 bench/native/check.py
```

A successful run exits 0 and reports how many native runs matched the reference interpreter and independent expectations. It also checks invalid sources, allocation failures, thread creation and C callers. To inspect a transaction with a lost acknowledgment, start from the [service example and its JSON output](native/README.md). For generated inputs that exercise the foreign boundary, use the [seeded differential harness](../tests/integration/differential/README.md).

## Choose a fixture

| Question | Start here |
| --- | --- |
| Which slot can a returned value borrow, and what can its caller still use? | [Borrow origins](borrow-origins/README.md), [borrowed results](borrow-results/README.md), [typed slices](slices/README.md), [UTF-8 views](utf8/README.md) |
| Does a collection keep the right elements when growth fails or iteration ends early? | [Collection tests and measurements](collections/README.md), [search and sort](algorithms/README.md) |
| Which instructions did the optimizer remove, and what permitted it? | [Inspect a decision and check the result](optimizer/README.md), [tabulated procedures](tabulate/README.md) |
| Can a worker finish, and who must settle each outstanding resource? | [Tasks, queues and communication](concurrency/README.md), [resource obligations](resource/README.md) |
| What crosses the boundary to C, Rust or the OS? | [Foreign declarations](foreign/README.md), [host results](host-results/README.md), [socket fixture](socket/README.md), [batch C exports](multi-export/README.md) |
| Did an application exercise this operation on its own inputs? | [DefraDB ordering](defradb-ordering/README.md), [FLAC checksum](md5/README.md), [FFmpeg record sorting](mutable-records/README.md) |

For other operations, follow the method name from the [library guide](../std/README.md) or find its [integration test](../../docs/repository-architecture.md#test-locations-and-entry-points). Check the fixture's prerequisites before invoking its script. Some compare a pinned Rust version or require a separately built application.

## Revisit a measurement

A study's table describes the revision, inputs, host and interval recorded with that run. For example, the [algorithm clock](algorithms/README.md) includes construction and disposal, while the [slice traversal clock](slice-iter/README.md#resident-traversal) starts after preparation. Use the local protocol when reconstructing a ratio. Some readers consume archived samples, and some drivers need the original compiler because they instrument its generated C. From the repository root, `python3 scripts/artifacts.py restore core` supplies the original Core samples in the `core` group. For other groups and retrieval from a historical Git tree, see [restoration](../../docs/artifacts/README.md#restore-evidence).

When updating a fixture, document the working directory, tool versions, one runnable command and the outcome that identifies success. Record a new timing with its own revision and protocol. Keep the old source, failures and raw observations traceable through the [artifact guide](../../docs/artifacts/README.md) and [documentation standard](../../docs/documentation.md).
