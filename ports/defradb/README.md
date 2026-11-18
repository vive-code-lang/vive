# DefraDB port

This directory contains two kinds of executable work: a patched Rust DefraDB checkout that calls checked Vive procedures, and a separate bounded native document service assembled from Vive and C. Neither is a complete DefraDB rewrite or evidence of whole-database parity.

For the standalone service, start with the [build and client guide](natural_rest_server/README.md). For the bounded collection protocol, see the [typed client](bootstrap_typed_client/README.md) and [natural-document example](bootstrap_typed_client/natural-documents.md). The [query-policy protocol](bench/query_policy/README.md) and its linked result directories retain separate benchmark conditions and measurements; they are not current performance claims.

The integration below builds a Rust DefraDB checkout with query, merge and storage-key operations supplied by checked Vive procedures. Its materializer is [port.py](port.py), and its public probes are in [tests/upstream](tests/upstream/). The reference is `sourcenetwork/defradb.rs` at `76e33a06a85d4e5108a59f2aac92070df70e51de`.

| Path | Implemented in Vive | Handled by DefraDB |
| --- | --- | --- |
| [LIKE](like/like.vive) | Match an entire UTF-8 byte sequence. Only `%` is a wildcard. Both document and index filters call the generated matcher. | Rust checks value types, applies Unicode lowercase for insensitive operators, and negates the result when requested. |
| [Pagination](limit/limit.vive) | Decide whether a limit is satisfied before polling and whether the next row would be skipped or emitted. | The Rust node awaits the child, retains a deep copy of the last emitted document, maintains counters and statistics, and owns the child lifecycle. |
| [Field ordering](order_by/) | Compare field kinds and binary64 numbers, use the standard byte comparator for text and serialized objects, and apply each key's direction with a bounded Surface `Relation`. Indexed prefix grouping and stable sorting use this comparison. | Rust projects JSON values, recursively visits array elements, retains the pending document and drives the original stable sort. |
| [Cursor pagination](cursor/) | Select forward pulls, boundary skips, page completion and lookahead, and choose how to fill, trim and emit indexed or scanned backward windows. | Rust polls the child, owns documents and deques, captures token fields, and encodes the public cursor. |
| [Autocommit read streams](surface/doc_stream_action.vive) (optional Surface build) | Choose whether a row, pull error, EOF, explicit close or Drop keeps or releases a read stream. | Rust owns and polls the stream, awaits close, and discards its read transaction after destroying the inner stream. |
| [Last-write-wins register](lww/merge.vive) | Decide which reads a merge needs, compare unsigned priorities and raw bytes, and choose rejection, deletion or replacement. | Rust validates deltas, encodes keys and priorities, and executes the requested reads and writes in the caller's transaction. |
| [Counter delta validation](counter_delta/checked.vive) | Match the numeric kind, decode big-endian Int64, Float32 and Float64 increments, and decide whether a positive-only counter may accept them. | Rust constructs the public numeric value or merge error. Counter arithmetic and storage use the pinned implementations. |
| [Document field validation](field_validation/) | Skip the reserved ID, distinguish missing, null, incompatible and wrong-sized values, and validate scalar-array element kinds and storage representations. | Rust iterates schema fields in order, checks scalar and relation compatibility, and constructs the original errors. |
| [Index ordering](index_order_prefix/ordering.vive) | Compare the prepared query paths, index field names and directions directly. The Rust planner lends its slices to the generated Vive helper. | Both root and child planners retain index selection and plan construction. |
| [Index ranking](index_ranker/rank.vive) | With `--native-core CORE`, one checked call per nonempty filter-index batch tests eligibility, scores the covered index prefix and returns the original index ordinal. It prefers the lowest estimated count, then the highest shape score. A missing estimate on any usable index makes shape decide the batch. Exact ties retain the earliest index. | Rust extracts filter conditions once when a scalar index has fields. It packs field identities, operator tags and each index’s optional estimate into one batch. Rust retains the original condition values and constructs the winning scan and its ordering prefix. |
| [CID binary frames](cid_frame/) | `--cid-frame-core CORE` writes the canonical CIDv0 or CIDv1 frame used by block builders, binary priority-head keys and CIDv1 text ordering. | Rust supplies a typed CID with at most 64 digest bytes. Existing storage prefixes and CID parsing stay with their callers. |
| [CID binary parsing](cid_parse/) | `--cid-parse-core CORE` decodes the first binary CID in blockstore and merge-marker keys. | Rust retains the marker prefix and constructs the typed CID from the returned digest span. The short CIDv0 digest path retains the pinned standard-library I/O diagnostic. |
| [CIDv1 text](cid_text/) | `--cid-text-core CORE` writes canonical lowercase, unpadded base32 from an encoded CIDv1 into the existing inline buffer. | Rust retains the CIDv0 base58 path. Head and link ordering both use the resulting text. |
| [Block SHA-256](block_sha256/digest.vive) | `--block-sha256-core CORE` hashes serialized block bytes with the checked SHA-256 leaf. | Rust owns DAG-CBOR encoding, multihash framing, and CIDv1 construction. |
| [DAG-CBOR block item heads](dag_cbor_head/) | `--dag-cbor-head-core CORE` emits the shortest major-type and argument prefix for LWW, counter and composite blocks. | Rust still orders map keys, copies field bytes, writes CID payloads and encodes other deltas through serde. |
| [DAG-CBOR CID links](dag_cbor_cid/upstream.patch) | `--dag-cbor-cid-core CORE` writes typed link bytes through the existing checked binary CID writer. | Rust retains DAG-CBOR tag 42, its identity prefix, and the encoded length. This option also enables the binary frame writer for storage keys. |
| [Document UUIDv5](docid_v5/uuid.vive) | Hash the SDN namespace and canonical CID text or UTF-8 seed, then set the UUID version and variant bits. Enable it with `--docid-v5-core core`. | Rust retains the original CID for content-derived IDs and formats the resulting UUID. |
| [Ascending unsigned storage keys](uvarint/) | Select the canonical prefix and payload for each `u64`, and read the width and value from a borrowed byte slice. A [standalone Surface receiver](../../surface/tests/algorithms/storage-uvarint/README.md) exercises the same Rust key callers. | Rust appends to the caller's `Vec<u8>`, returns the original suffix, and supplies the public error messages and signed wrappers. |
| [Document-index keys](doc_index_key/key.vive) (native Core build) | Construct the complete short-ID lookup key or alias scan prefix, including the empty-ID case and the ordered integer bytes. | Rust returns the owned key bytes and performs the lookup or scan. |
| [Block-head priorities](head_priority/decode.vive) | Decode the height stored in a legacy block-head value. | Rust promotes the result into document and collection head sets on open and owns the iterator and migration transaction. |
| [Head-set operands](head_set/operand.vive) and [composition](head_set/compose.vive) | Select how adding or superseding a head affects a missing, superseded or live head. Select the image when composing two operations on the same name or applying an operand to the current head state. | Rust retains the selected image’s full 64-bit priority, canonicalizes the function, encodes the operand and commits it to Regolith. |
| [Unique-index conflicts](unique_index/compare.vive) (native Core build) | Compare two public document IDs with the [standard byte-order procedure](../../core/std/byte_order.vive). The smaller ID keeps the conflicting index entry. | Rust resolves the stored holder to its public ID, maintains the index, keeps both live documents and publishes the conflict event. |
| [Stale unique-index holders](stale_unique/action.vive) | After a unique violation, choose whether to read the holder, its document body or its deletion marker. Reuse the entry for the same holder or a missing or deleted document, and refuse a competing live holder. | Rust performs each selected read or write in the current transaction and reports storage errors. The native two-replica path still resolves a live conflict by comparing public document IDs. |
| [Unique-index deletion](../../core/std/byte_order.vive) | Compare a nonempty shared slot’s opaque owner bytes with the deleting document’s encoded short ID. Native Core uses standard byte equality. The default profile uses the [RustHost evaluator](unique_delete/action.vive). | Rust builds the document-specific null key or reads the shared key, and deletes it unless another owner holds it. |
| [Document IDs](docid/parse.vive) | Find the text version separator, decode and validate its unsigned LEB128 version, and locate the UUID within a binary ID. | Rust uses the pinned multibase and UUID libraries, constructs the public errors, and retains the original ID generation and serialization. |
| [Document-create admission](create_admission/admission.vive) | Order the public-ID and deleted-marker reads after the short-ID lookup, then admit creation or reject a live or tombstoned collision. | Rust reads the transaction’s mappings, formats the errors, and registers the admitted document and its owner. |
| [Upsert action](upsert/action.vive) | Select create, update, or multiple-match rejection from the number of permitted matches and the input arguments present. | Rust resolves the filter, reads the chosen document, applies prepared writes, and keeps the legacy input iteration. |

The query planner shares each registered collection version with its scan nodes. A single candidate index uses a borrowed comparison. When several candidates can compete, the planner prepares field IDs on reuse and keeps them with that schema. Scan and projection nodes share the field-position map until a projection adds a field or alias.

Core procedures borrow slices directly from DefraDB. The installer generates native C workers and Rust modules for each consuming crate. Cargo builds the C for its selected target and profile, then links it into the crate. Rust accessors lend native records and nested strings to a call. Byte-oriented procedures receive the original byte slice.

The optional `--native-core` port also compiles the index ranker and selected storage workers. Limit and cursor nodes use the same direct scalar binding in both configurations. The [packed-word adapters](native_query/borrowed.vive) remain benchmark controls.

Limit reads five unsigned words and selects stop (0), skip (1) or emit (2). The backward cursor reads four words and selects indexed fill (0), scanned fill (1), emit (2) or drain (3). A populated cursor in the forward-only skip state refuses. The [Rust adapter](native_query/binding.rs) then obtains the original scalar result, including `(false, 4)` for this invalid state. Rust retains the deque, child polling, errors and cancellation.

The older [copied limit](limit/native.vive) and [copied cursor](cursor/native.vive) entries remain runnable controls. Their allocation can refuse before the policy executes. The borrowed entries require no allocation for their input.

Every generated port checks unfiltered updates and deletes against the current transaction's document access policy. Unreadable rows are skipped. A readable row without the requested write grant refuses the statement. An installed application write validator receives the IDs selected from the current transaction view, including rows staged earlier in the transaction. The validator runs before document-access filtering. Standalone preparation also passes the full collection schema to that validator. These checks run only when a document policy or write validator applies. The supplied upstream checkout remains the control.

The ordering worker declares four read-only host records in Surface. It
indexes the planner’s condition and field slices, requires a single segment
in each query path, and compares that segment with the original Rust field
name. The member map connects the declared fields to Rust members, including
the test for descending order. Cargo compiles the binding for the target’s
record layout. [Ordering worker](index_order_prefix/ordering.vive) · [Member map](index_order_prefix/members.txt) · [Rust caller](index_order_prefix/borrowed.rs)

## Run

Pass `--native-providers` to `port.py` to enable in-tree SHA compression in
the selected DocID, block hash, block verification and document-delete
archives. The same flag on `natural_blockstore/build.sh CORE OUT` enables both
hash providers and IEEE CRC32 in journal framing. Omit it for a portable build.


Use Lean 4.19 and the Rust toolchain specified by the pinned checkout. Run these commands from the Vive repository root. Use an empty Cargo target directory for each checkout when comparing builds. A shared target can retain Rust artifacts from another checkout even when Cargo picks up the new native archive.

```sh
(cd core && lake build surfaceCompiler nativeC)
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/new/defradb-vive --check query crdt storage docid db
```

Run `python3 ports/defradb/tests/upstream/field_order.py /path/to/defra` against the built CLI to exercise stable ties, missing values and both sort directions before and after creating and reopening an index.

To use native C for limit, backward cursor and unique-index decisions, build `nativeC` and pass its Core directory when creating the checkout. The materializer uses Clang and `ar` to build static archives for the query, DB and storage crates. On a refused query call the adapter evaluates the same checked RustHost procedure.

When concurrent live documents claim the same unique value, pinned Rust assigns the index entry to the smaller public document ID. The DB passes both UTF-8 strings directly to the native comparison. Equality keeps the current holder. A refused native call uses Rust’s original string comparison. Ordinary local duplicate writes still return a unique-constraint error.

```sh
(cd core && lake build surfaceCompiler nativeC)
python3 -m ports.defradb.tests.bindings.borrowed_query core
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/new/defradb-native --native-core core --check query storage db
(cd /path/to/new/defradb-native && cargo build --locked --profile super-dev -p cli --bin defra)
```

The pinned two-peer test creates two documents with the same unique value before replication starts. It checks both full scans and the indexed owner on each peer. Run it from the generated checkout with its CLI selected.

```sh
DEFRA_CONFORMANCE_BINARY="$PWD/target/super-dev/defra" cargo test --locked --profile super-dev -p conformance --test tla_conformance parity::parity_unique_twins_rust_rust -- --exact --ignored
```

Add `--surface surface` with `--native-core` to link two checked Surface policies into the DB crate. The [array policy](surface/array_compatible.vive) decides scalar-array compatibility. The [read-stream policy](surface/doc_stream_action.vive) keeps an autocommit stream open after a row or pull error, closes it at EOF or explicit close, and chooses synchronous release on Drop. Rust owns the inner stream and read transaction, snapshots index-fetch counts, and destroys the inner stream before discarding the transaction.

```sh
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/new/defradb-surface --native-core core --surface surface --check db
```

Add `--go-view-truncate` to reproduce Go's whole-collection truncate behavior for materialized views. At the Rust pin, truncating the view leaves its persisted rows visible. This option deletes the target view's cache keys in the existing metadata transaction. It uses the root ID from the view definition and the same Vive-backed ascending integer encoder used when the rows are stored. Truncating the source leaves its dependent views populated until they are refreshed.

The public probe checks the affected view, a sibling and the source before and after reopening the same Regolith store. It also checks that a virtual view keeps following the source.

```sh
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/new/defradb-views --go-view-truncate
(cd /path/to/new/defradb-views && cargo build --locked --profile super-dev -p cli --bin defra)
python3 ports/defradb/tests/upstream/view_truncate.py /path/to/new/defradb-views/target/super-dev/defra
```

Add `--go-create-status` to return HTTP 400 when a named-collection REST create encounters a deleted document with the same ID. Pinned Rust returns 500 for this error. Both Go pins return 400 and preserve the tombstone. A duplicate live document returns 409 in all three products.

Add `--go-upsert` to record every supplied update field in the matched document’s history. An empty update records a composite commit. If the filter matches nothing, the upsert creates the document and returns it only when the new values match the filter. An update to an existing match still returns that document if its new values fall outside the filter. Variables used for the upsert’s `update` argument must have the collection’s mutation input type. The parser checks the declaration across operations and fragments before executing the selected operation. A nullable declaration needs a default, and a non-null declaration cannot have one.

```sh
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/new/defradb-upsert --go-upsert
(cd /path/to/new/defradb-upsert && cargo build --locked --profile super-dev -p cli --bin defra)
python3 ports/defradb/tests/upstream/upsert_go.py /path/to/new/defradb-upsert/target/super-dev/defra
```

Add `--go-operation-names` to execute the chosen mutation inside an explicit transaction and reject unknown names on ordinary GraphQL documents. The HTTP regression selects one of two writes, then checks that only the chosen row survives commit and restart. Run `python3 ports/defradb/tests/upstream/operation_names.py /path/to/defra` against the resulting CLI.

Add `--go-operation-explain` to include ordinary operation-name selection and run `@explain` for the selected query or mutation with its variables. Execute mode uses the request's transaction, so an explained write can be committed or discarded with other writes. For reads governed by a document policy or an application validator, the result omits physical scan and join counters. This also applies when a related collection may supply protected rows. Simple and debug modes use the Rust plan rendering. Run `python3 ports/defradb/tests/upstream/operation_names.py /path/to/defra --explain` to exercise an explained update, discard and reopen.

Add `--guard-ffi-delete` to make the singular C `delete_collection` export use the same active-version deletion operation as `delete_collections(..., true)`. It refuses a populated active collection even when another local version exists. For an ordinary collection, truncate its documents before removing the active version. To clear a populated materialized view first, also enable `--go-view-truncate`. The upstream Rust helper used by the original export removes schema metadata and leaves document bodies on disk, so installing the same schema again can expose the old documents.

```sh
python3 ports/defradb/port.py /path/to/defradb.rs /path/to/new/defradb-ffi --guard-ffi-delete
(cd /path/to/new/defradb-ffi && cargo test --locked --profile super-dev -p ffi --lib collection::write::tests::test_delete_collection)
```

Build the C emitter and run the two standalone ABI probes with Clang. This also works with the whole-port plan's Vive revision `0009ef0cde2ac11d1a592d683b34b492edc88784`.

```sh
(cd core && lake build nativeC)
python3 -m ports.defradb.tests.bindings.native_limit core
python3 -m ports.defradb.tests.bindings.native_cursor core
```

The two positional arguments to `port.py` are a local Git repository containing the Rust pin and the path for the new checkout. Omit `--check` to materialize just the port. Set `CARGO_TARGET_DIR` if you want to reuse compiled dependencies. The runner leaves the input repository untouched and runs Cargo with the lockfile and default features.

`query` runs the upstream query library suite, compares the new matcher to the original DP matcher, and compares limit and cursor traces against the original nodes. The cursor oracle shares the production page-info type to satisfy Rust's `PlanNode` trait. All of its pinned node methods are retained. The traces include EOF, errors, cancellation, reinitialization, child calls, tokens, retained documents and iteration counts. `crdt` exercises the public merge API on in-memory Regolith transactions and checks storage errors and operation order. `storage` runs the upstream storage package and covers every prefix, truncation, noncanonical forms, exact output and signed ordering. `db` loads real documents, queries them through GraphQL, and runs the upstream limit-pushdown and merge-reseeding cases.

`docid` runs the core and document packages and the database ID-mapping tests. The parser fixture checks canonical output, accepted multibase and UUID spellings, version overflow and exact error precedence.

To exercise HTTP and replication, build the CLI in the original and ported trees. Give the two binaries distinct paths, especially if you share a Cargo target directory.

```sh
cargo build --locked --profile super-dev -p cli --bin defra
python3 ports/defradb/tests/upstream/http_replication.py /path/to/original/defra /path/to/ported/defra
python3 ports/defradb/tests/upstream/storage_reopen.py /path/to/original/defra /path/to/ported/defra
python3 ports/defradb/tests/upstream/cursor_pages.py /path/to/original/defra /path/to/ported/defra
python3 ports/defradb/tests/upstream/docid_crud.py /path/to/original/defra /path/to/ported/defra
python3 ports/defradb/tests/upstream/create_admission.py /path/to/ported/defra --reader /path/to/original/defra
python3 ports/defradb/tests/upstream/upsert.py /path/to/ported/defra --reader /path/to/original/defra
python3 ports/defradb/tests/upstream/stale_unique.py /path/to/ported/defra --reader /path/to/original/defra
python3 ports/defradb/tests/upstream/indexed_like.py /path/to/original/defra /path/to/ported/defra
```

The probe starts a writer and a replica on loopback for each pairing of original and ported binaries. It compares document IDs, replicated values and ordered pages before and after an update to the writer.

The storage probe opens the same Regolith store in both directions across clean process restarts. It creates collection 240 to exercise a two-byte collection ID, checks an indexed read, then updates its indexed value and inserts another document. The offline store dump must show that the original `before` posting disappeared and only the `after` and `other` postings remain. The probe uses the CLI's rendered key text. The codec fixture compares raw bytes directly.

The cursor probe creates five documents under a local access-control policy. The owner can read all five and the anonymous reader can read two. It compares forward and backward pages, both endpoint tokens, zero-size probes and continuation flags for an unindexed `_docID` order and an indexed rank order.

## Observable semantics

- A directly constructed `LimitNode(Some(0))` returns no rows and never polls its child. The GraphQL planner translates `limit: 0` to unlimited. In the stored-document fixture, that query returns all five non-null strings.
- An existing upstream issue affects pagination when a rank index caps candidates before access checks. With A and D visible out of four documents, both original and ported CLIs returned A and D before indexing and only A after indexing for `limit: 2`. The unbounded query still returned A and D. [Reproduction and cursor controls](../../docs/vive/research/defradb-2026-10-25/independent-controls.md#2-ordinary-limitoffset-and-cursor-pagination-differ)
- A negated LIKE on a null or non-string value passes the residual filter but fails the index value filter. The public probe observes the absent and explicitly null rows for `_nlike: "%%"` only before indexing.
- In pinned Rust, `_ilike: "A%B"` matches `ab` and `AB` with and without the string index. The public LIKE probe checks the index reads in each plan. At Go revisions `a19570c8` (current), `53f0e76a` (compatibility) and `c4b4e2c6` (FFI corpus), the same HTTP query returns both rows on a collection scan and neither on the indexed path.
- On an equal LWW priority, only strictly greater bytes win. An empty incoming value deletes the stored value when applied. A later nonempty value at that same priority can resurrect it.
- The `storage::keys::utils` codec emits `00` for zero and `F9 08 F0` for 2288. It also accepts noncanonical inputs, including `F8 00` for zero. DefraDB's separate `storage::encoding` codec emits `88` for zero and retains its original implementation.
- Block-head priority values use a separate seven-bit LEB128 decoder. Legacy Rust head migration keeps the accumulated low bits at EOF and returns zero if it reaches an eleventh byte. Both pinned Go HeadSet readers reject incomplete or overflowing heights. Modern typed head sets use their own stricter decoder.
- When a child arrives before its parent, the head set records that the missing parent has already been superseded. Adding the parent later consumes that marker, leaving the child as the live tip. Adding an already live head preserves its first priority.
- Document IDs use a separate LEB128 version prefix. For an overlong encoding of version 1, Rust takes the UUID from binary offset 1. Rust rejects version 65,537 and reports `InvalidVersion(1)`; Go at `a19570c8` accepts it after narrowing. A canonical version-1 binary ID has 17 bytes in pinned Rust and 19 bytes in that Go revision.
- This port follows the pinned Rust LIKE behavior. On Go revision `a19570c8200a4e4d98fb572183157e828379cb98`, `xyz` against `%` and `abc` against `a%b%c` return false, while Rust and Vive return true. Go also matches `aba` against `aba%aba`, while Rust and Vive reject it.

The patches retain context from the pinned Rust source. See the [upstream provenance and notices](../../docs/licensing.md#retained-upstream-research-material).
