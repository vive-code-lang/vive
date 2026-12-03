# DefraDB port

To create a collection, write documents and query them over HTTP, start with the [local document service](natural_rest_server/README.md). It runs checked Vive procedures behind a C server on loopback. Its supported schemas have one or two nullable scalar fields. The guide takes you from an empty directory to reading a document after a restart.

To exercise Vive inside the upstream database, build the [Rust integration](integration.md). The installer adds checked query, merge and storage operations to a fresh checkout of a pinned DefraDB revision. Rust runs the rest of the database, including the query nodes, transactions and replication. The integration guide identifies the caller for each replacement and gives commands for comparing the two CLIs. Complete database parity remains a project goal.

## Run

The smallest check of the local service runs its GraphQL point planner in process. From the Vive root, use Python 3.11+, the [Core toolchain](../../core/README.md#try-it), Clang and `ar`. Run `./dev build` once to build the compiler.

<!-- vive:run -->
```sh
work=$(mktemp -d)
./dev consumer defradb plan --build "$work/plan"
```

Look for `"qualified": true` and `"reference": "book-fields"`. The runner compares the selected fields, borrowed names and alias errors against an independent expectation for a `Book` collection. Reuse the build directory while editing. The [planner guide](natural_rest_server/README.md#check-a-graphql-point-plan-while-editing) shows how to save and reduce a differing query. For the Rust CLI, see [Build the port](integration.md#build-the-port).

## Follow a document through the code

| Task | Start here |
| --- | --- |
| Send a schema, create a document and inspect its ID | [HTTP service](natural_rest_server/README.md), [typed client protocol](bootstrap_typed_client/README.md), [document example](bootstrap_typed_client/natural-documents.md) |
| Understand who owns a row after insertion | [Two-slot table](bootstrap_owned_table/README.md), [collection registry](bootstrap_collections/README.md), [terminal client](bootstrap_collections/command_client/README.md) |
| Decode a typed field and query the stored value | [Input frames](bootstrap_typed_input/README.md), [field values](bootstrap_typed_fields/README.md), [typed collection](bootstrap_typed_collection/README.md), [scan cursor](bootstrap_typed_scan/README.md) |
| Build an unsigned document and derive its ID | [Genesis and updates](genesis_block/README.md), [identity layout](genesis_identity/README.md), [last-write-wins field](genesis_block/LWW.md) |
| Encode or inspect a block and its content identifier (CID) | [DAG-CBOR item heads](dag_cbor_head/README.md), [block reader](dag_cbor_read/README.md), [CID writer](cid_frame/README.md), [CID parser](cid_parse/README.md) |
| Check persisted bytes and follow their dependencies | [Block verification](block_verify/README.md), [history traversal](dag_history/README.md), [Regolith LZ4](regolith_lz4/README.md), [SHA-1](sha1/README.md), [SHA-256](sha256/README.md) |

## Observable semantics

When a query changes after adding an index, compare the same data and access policy before indexing, after indexing and after reopening the store. The [Rust probes](integration.md#compare-through-the-cli) exercise those transitions. The [compatibility notes](integration.md#observable-semantics) describe the behavior of the pinned Rust and Go callers. The [indexed-window correction](fixes/indexed_window/README.md) runs as a separate patch. For a stock-engine comparison, follow the [indexed reopen protocol](tests/upstream/INDEXED-REOPEN.md).

The [number conversion fixture](bench/number_projection/README.md) checks the binary64 bits that sorting receives. The [query-policy study](bench/query_policy/README.md) and [backward-pagination study](bench/page_comparison/README.md) report timing and size for their recorded builds. Consult the study's revision and timing boundary before reusing a measurement.

For a new replacement, document its public caller, the operation Vive performs, the remaining host work and a command that exercises the path. Link it from the relevant task above. [Porting guide](../README.md) · [Documentation standards](../../docs/documentation.md) · [Upstream notices](../../docs/licensing.md#retained-upstream-research-material)
