# Run checked Vive operations in Rust DefraDB

[The installer](port.py) checks out Rust DefraDB at a fixed revision, generates native C workers and Rust bindings from the current Vive source, then patches the Rust callers. Cargo builds the workers for the consuming crate and links them into the regular `defra` binary. The default installation changes query planning, filtering, merges and storage keys. You can also [select individual replacements](#select-a-replacement) or [change particular public behaviors](#opt-in-to-a-behavior-change). For the standalone HTTP service, use its [own build and client](natural_rest_server/README.md).

## Build the port

Start in the Vive root with Python 3.11+, the [Core toolchain](../../core/README.md#try-it), Clang, `ar`, Git and stable Rust. The [upstream workspace](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/Cargo.toml) requires Rust 1.98 or newer. Cargo needs access to the locked dependencies or a populated cache.

Set `upstream` to a local Git repository containing the Rust revision below. If you need a copy, clone [sourcenetwork/defradb.rs](https://github.com/sourcenetwork/defradb.rs). The installer reads from that repository and writes a new sparse checkout in its second argument. Keep the shell variables for the following examples.

```sh
upstream=/path/to/defradb.rs
pin=76e33a06a85d4e5108a59f2aac92070df70e51de
work=$(mktemp -d)
port=ports/defradb
probes=$port/tests/upstream
(cd core && lake build surfaceCompiler nativeC)
python3 "$port/port.py" "$upstream" "$work/ported"
(cd "$work/ported" && cargo build --locked --profile super-dev -p cli --bin defra --target-dir target)
candidate="$work/ported/target/super-dev/defra"
python3 "$probes/cursor_pages.py" "$candidate"
```

`port.py` prints the output directory once the replacements are installed. The final command starts a temporary node on loopback, creates documents with different read permissions and exercises forward and backward pagination. Expect `14 indexed and unindexed GraphQL cursor pages passed`. It checks rows, endpoint tokens and continuation flags for an unindexed document-ID order and an indexed rank order. [Cursor probe](tests/upstream/cursor_pages.py)

After changing a Vive procedure or patch, rerun the installer in a fresh output directory. Keep a separate Cargo target directory per checkout. Sharing one can reuse Rust artifacts from a different build even after the native archive changes.

## Compare through the CLI

Build the stock binary from the same revision and profile. Use the variables from [Build the port](#build-the-port). Each two-binary probe accepts the stock binary first and the candidate second unless it names a `--reader`.

```sh
git clone --no-checkout "$upstream" "$work/stock"
git -C "$work/stock" checkout --detach "$pin"
(cd "$work/stock" && cargo build --locked --profile super-dev -p cli --bin defra --target-dir target)
stock="$work/stock/target/super-dev/defra"
python3 "$probes/cursor_pages.py" "$stock" "$candidate"
```

The second argument adds a comparison of the complete page responses, including the cursor tokens, to the assertions in the one-binary run. For other operations, choose the probe that observes the changed behavior. Run from the Vive root in the same shell.

| Behavior to check | Command |
| --- | --- |
| Replicated IDs, values and ordered pages before and after an update, with pairs of writer and replica binaries | `python3 "$probes/http_replication.py" "$stock" "$candidate"` |
| Reopen a Regolith store in each direction and check that an update replaces the old index posting | `python3 "$probes/storage_reopen.py" "$stock" "$candidate"` |
| Stable multi-field sort with ties and missing values before and after index creation and restart | `python3 "$probes/field_order.py" "$candidate"` |
| Compare indexed and scanned LIKE results | `python3 "$probes/indexed_like.py" "$stock" "$candidate"` |
| Compare document ID handling through CRUD | `python3 "$probes/docid_crud.py" "$stock" "$candidate"` |
| Reopen the candidate's store with stock Rust after a create collision, an upsert or a stale unique holder | `python3 "$probes/create_admission.py" "$candidate" --reader "$stock"` and the same arguments to `upsert.py` or `stale_unique.py` |

The storage probe creates collection 240 to exercise a two-byte collection ID and reads the CLI's rendered keys from an offline dump. For exact bytes, use the [codec fixture](tests/upstream/uvarint.rs). For separate Rust and Go stock-engine comparisons, see the [indexed reopen protocol](tests/upstream/INDEXED-REOPEN.md).

## Check a crate before and after installation

Add `--check` with one or more suite names to the installer. It copies the independent fixtures into the new checkout, runs the selected suites on the original implementation, installs the port and runs the suites again, including applicable port-specific tests. All Cargo invocations use the lockfile, default features and `super-dev` profile. The final checkout contains the port.

```sh
python3 "$port/port.py" "$upstream" "$work/query-check" --check query
```

| Suite | What it exercises |
| --- | --- |
| `query` | Query library, original LIKE matcher and full limit/cursor node traces. The fixtures compare EOF, cancellation, errors, child calls, tokens, retained documents and iteration counts. |
| `crdt` | Public merge operations in Regolith transactions, counter deltas, storage errors and the order of reads and writes. |
| `storage` | Storage package, integer prefixes, truncated and noncanonical keys, signed ordering and unique-index deletion. |
| `docid` | Core and document crates plus DB ID mappings, accepted text encodings and the order of parser errors. |
| `db` | GraphQL queries on stored documents, heads, schema validation, prepared writes, limit pushdown and unique-index conflicts. Surface streams and view truncation have additional tests when enabled. |

For a direct ABI check, run `make PYTHON=python3 test-defradb-unit test-defradb-bindings` from the Vive root. These targets exercise the [borrowed query frame](native_query/borrowed.vive) and the [copied limit](limit/native.vive) and [cursor](cursor/native.vive) exports. The five-word limit frame returns stop, skip or emit. The four-word cursor frame returns indexed fill, scanned fill, emit or drain. A populated cursor in its forward-only skip state refuses. The copied controls also exercise allocation failure. The integrated query nodes use the direct scalar bindings described below. [Binding fixtures](tests/bindings/) · [Historical frame measurements](../../core/bench/read-span/HOST.md)

## Where Rust calls Vive

For the default profile the installer writes C and generated Rust modules under each consuming crate. The [Cargo build script](build_bindings.rs) compiles the C with the crate's target and optimization level. Rust lends its slices, including nested strings, for the duration of a call. It owns the database objects and performs the selected reads, writes or child polls.

| Caller | Checked Vive operation | Rust responsibility |
| --- | --- | --- |
| [LIKE](like/like.vive) | Match the entire UTF-8 byte sequence with `%` as the wildcard. | Check input types, lowercase Unicode for insensitive operators and apply negation in document and index filters. |
| [Limit](limit/limit.vive) and [cursor](cursor/) | Stop, skip or emit a row. Choose lookahead and how to fill or trim an indexed or scanned backward window. | Poll the child, own the deque and documents, track statistics and encode cursor tokens. |
| [Field order](order_by/) | Compare kinds, binary64 numbers and byte sequences, then apply the requested direction. | Project JSON values, descend into arrays, group indexed prefixes and sort stably. |
| [Index ordering](index_order_prefix/ordering.vive) | Match single-segment query paths, names and directions against an index. | Select the scan in root and child planners. For one candidate, lend its records directly. For competing indexes, cache field identities with the collection version. [Member mapping](index_order_prefix/members.txt) · [Caller](index_order_prefix/borrowed.rs) |
| [Last-write-wins merge](lww/merge.vive) | Request reads, compare unsigned priorities and incoming bytes, choose rejection, replacement or deletion. | Validate the delta, encode keys and priorities, execute the operations in the caller's transaction. |
| [Counter delta](counter_delta/checked.vive) | Decode a big-endian Int64, Float32 or Float64 increment, check its kind and the positive-only rule. | Construct the numeric value or error, perform arithmetic and persist the result. |
| [Field validation](field_validation/) | Distinguish missing, null, incompatible and incorrectly sized fields, including scalar-array elements. | Walk the schema, check relations and construct public errors. |
| [Storage keys](uvarint/) | Encode an ascending unsigned integer or read its width and value. | Append bytes, return the remaining slice and supply signed wrappers and errors. [Surface fixture](../../surface/tests/algorithms/storage-uvarint/README.md) |
| [Head priority](head_priority/decode.vive) and [head sets](head_set/) | Decode a legacy height, determine which heads are live and compose updates. | Migrate heads on open, retain the full priority, encode operands and commit to Regolith. |
| [Stale unique holder](stale_unique/action.vive) and [unique deletion](unique_delete/action.vive) | Decide whether a holder can be reused and whether a shared slot belongs to the deleting document. | Read the holder, document and tombstone as requested. Build a document-specific key for nulls and delete the selected posting. |
| [Document ID](docid/parse.vive) and [create admission](create_admission/admission.vive) | Parse the version and UUID span, order collision checks and distinguish a live document from a tombstone. | Decode multibase, format errors, read and write mappings, register the document and its owner. |
| [Upsert](upsert/action.vive) | Select creation, update or multiple-match rejection from the permitted matches and supplied arguments. | Resolve the filter and apply the prepared writes. |

The installer also applies a [Rust write-policy patch](document_writes/upstream.patch). On unfiltered updates and deletes, an installed application validator receives IDs from the transaction view, including earlier staged writes, before access filtering. Standalone preparation passes the full schema to the validator. Document access checks skip unreadable rows and refuse the statement if a readable row lacks its write grant.

## Select a replacement

Pass these options when creating a new checkout. Paths such as `core` and `surface` are relative to the Vive root. `--native-c PATH` overrides the emitter for the default bindings. Each `--…-core core` selects the built Core directory for that additional archive.

| Option | Operation added to the port |
| --- | --- |
| `--native-core core` | [Rank filter indexes](index_ranker/rank.vive), construct [document-index keys](doc_index_key/key.vive), compare public IDs for [replicated unique conflicts](unique_index/compare.vive) and check deletion ownership with [byte equality](../../core/std/byte_order.vive). |
| `--surface surface` with `--native-core core` | Apply [scalar-array compatibility](surface/array_compatible.vive) and [autocommit stream lifetime](surface/doc_stream_action.vive). A row or pull error keeps the stream open. EOF, explicit close or Drop releases it. Rust destroys the stream before discarding the transaction. |
| `--cid-frame-core core`, `--cid-parse-core core`, `--cid-text-core core` | Independently select [binary CID writing](cid_frame/README.md), [binary key parsing](cid_parse/README.md) and [CIDv1 base32 text](cid_text/). Rust retains storage prefixes, typed CID construction and CIDv0 base58. |
| `--dag-cbor-head-core core`, `--dag-cbor-cid-core core` | Emit [canonical item heads](dag_cbor_head/README.md) or [binary CID links](dag_cbor_cid/upstream.patch) in blocks. The link option also enables the frame writer. Rust retains map ordering and tag 42 framing. |
| `--block-sha256-core core`, `--docid-v5-core core` | Hash [serialized blocks](block_sha256/digest.vive) or derive a [UUIDv5](docid_v5/uuid.vive) from canonical CID text or a seed. Rust constructs the final CID or formats the ID. |
| `--block-verify-core core` | [Verify block bytes](block_verify/README.md) on reads when the caller enables hash-on-read. Add `--verify-inbound` to verify received blocks too. |
| `--lww-history-core core`, `--delete-block-core core` | Read [unsigned LWW ancestors](dag_cbor_read/README.md) during commit-height backfill or encode [unsigned delete composites](genesis_block/README.md) and their CIDs. |
| `--native-providers` | Use the in-tree SHA instruction providers for the selected UUID, block hash, block verification and delete-block archives. The separate [native blockstore build](natural_blockstore/build.sh) accepts the same flag for SHA and IEEE CRC32 journal framing. |

For `--native-core`, Rust packs field identities, operators and estimates for the ranker. Vive returns the original index ordinal. If all eligible candidates have estimates, it prefers the lowest count and then the highest shape score. A missing estimate makes shape decide the batch. Exact ties keep the earliest candidate. Rust constructs the scan from the result.

For a replicated conflict, the smaller public document ID keeps the unique posting. Rust keeps both live documents and publishes the conflict event. If the native comparison refuses, the [caller](unique_index/binding.rs) compares the original strings. A local duplicate write returns a unique-constraint error. Exercise the two-peer case with the native profile. The test checks the full scan and the indexed owner on each peer.

```sh
python3 "$port/port.py" "$upstream" "$work/native" --native-core core --surface surface --check db
(
  cd "$work/native"
  cargo build --locked --profile super-dev -p cli --bin defra --target-dir target
  DEFRA_CONFORMANCE_BINARY="$PWD/target/super-dev/defra" cargo test --locked --profile super-dev \
    -p conformance --test tla_conformance parity::parity_unique_twins_rust_rust -- --exact --ignored
)
```

## Opt in to a behavior change

These switches install explicit corrections or Go-compatible behavior. To test one, add its switch to the [build command](#build-the-port) with a fresh output path and run the corresponding probe on that CLI. The [indexed visible-row window fix](fixes/indexed_window/README.md) has a separate patch and test procedure.

| Switch | Observable behavior | Check |
| --- | --- | --- |
| `--go-view-truncate` | Truncating a materialized view clears its cached rows in the metadata transaction. Truncating the source keeps dependent views populated until refresh. | [View, sibling and source after reopen](tests/upstream/view_truncate.py) |
| `--go-create-status` | A named-collection REST create colliding with a deleted ID returns HTTP 400 and preserves the tombstone. Pinned Rust returns 500. A live collision returns 409. | [REST status patch](create_admission/rest_status.patch) |
| `--go-upsert` | A matched update records every supplied field, including a composite commit for an empty update. On zero matches, return the created document if it satisfies the filter. An existing match is returned even if it leaves the filter. The parser requires the collection's mutation input type across operations and fragments, with a default for nullable declarations and without one for non-null declarations. | [Upsert probe](tests/upstream/upsert_go.py) |
| `--go-operation-names` | Select the named mutation inside an explicit transaction and reject unknown operation names. | [Named mutation, commit and restart](tests/upstream/operation_names.py) |
| `--go-operation-explain` | Includes named-operation selection. Execute mode runs the chosen operation with its variables and transaction. Protected reads, including through relations, omit physical scan and join counters. Simple and debug modes use Rust plan rendering. | Run the [named-operation probe](tests/upstream/operation_names.py) with `--explain`. |
| `--guard-ffi-delete` | Singular C collection deletion refuses a populated active version. Truncate the collection first. For a materialized view, also enable `--go-view-truncate`. | In the generated checkout run `cargo test --locked --profile super-dev -p ffi --lib collection::write::tests::test_delete_collection`. |

## Observable semantics

The following distinctions matter when choosing an oracle. The Rust baseline throughout is the installer pin. Go revisions identify separate observations.

- **Pagination.** A direct `LimitNode(Some(0))` stops before polling. The GraphQL planner interprets `limit: 0` as unlimited. At the pin a rank index can cap candidates before access checks. For four rows with A and D visible, both stock and integrated Rust returned A and D before indexing and only A after indexing for `limit: 2`. The unbounded query returned both. [Reproduction and cursor controls](../../docs/vive/research/defradb-2026-10-25/independent-controls.md#2-ordinary-limitoffset-and-cursor-pagination-differ)
- **Pattern matching.** On a scan, negated LIKE accepts null and non-string rows. Index evaluation filters them out. Rust `_ilike: "A%B"` matches `ab` and `AB` with and without the index. Go `a19570c8`, `53f0e76a` and `c4b4e2c6` returned both on a scan and zero on the indexed path. Go `a19570c8` also rejected `xyz` against `%` and `abc` against `a%b%c`, and accepted `aba` against `aba%aba`. Rust and Vive gave the opposite answers for these three patterns. [Indexed probe](tests/upstream/indexed_like.py) · [Rust differential](like/differential.rs)
- **Merges.** On equal LWW priorities, strictly greater bytes win. Applying an empty value deletes the stored value. A later nonempty value at that priority can resurrect it. A child arriving before its parent marks the parent superseded. Adding the parent consumes the marker and leaves the child live. Re-adding a live head preserves its first priority. [Merge transaction tests](lww/transactions.rs) · [Head-set operations](head_set/)
- **Storage keys and heights.** The ascending codec emits `00` for zero and `F9 08 F0` for 2288, and accepts `F8 00` for zero. Rust's separate `storage::encoding` emits `88` for zero. Legacy block-head priorities use seven-bit LEB128. At EOF Rust migration keeps accumulated low bits and at byte eleven it returns zero. The two pinned Go HeadSet readers reject truncated or overflowing heights. Modern typed head sets have their own stricter decoder. [Key fixture](tests/upstream/uvarint.rs) · [Migration fixture](tests/upstream/head_priority.rs)
- **Document IDs.** The ID version has its own LEB128 prefix. Rust takes the UUID from offset 1 for an overlong encoding of version 1. It rejects version 65,537 with `InvalidVersion(1)`. Go `a19570c8` accepts it after narrowing. A canonical version-1 ID occupies 17 bytes in Rust and 19 in that Go revision. [ID fixture](tests/upstream/docid.rs)

[DefraDB guide](README.md) · [Upstream provenance and notices](../../docs/licensing.md#retained-upstream-research-material)
