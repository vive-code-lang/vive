# Storage, values and CRDTs: constraints on Vive

Source study, 2026-10-25. Rust pin: `76e33a06a85d4e5108a59f2aac92070df70e51de`; Go pin: `a19570c8200a4e4d98fb572183157e828379cb98`. This memo records code inspection, not newly run benchmarks or integration tests. Existing tests below were inspected, not executed. Proposed interfaces and language rules are proposals.

## The most consequential result

DefraDB needs several distinct meanings of a value to coexist: its schema meaning, its in-memory representation, its order-preserving index encoding, its local persistent representation, its canonical content-addressed representation and its JSON presentation. Vive should make those boundaries explicit and cheap. It should not make one universal serialization, equality, integer or ownership rule stand in for all six.

The strongest language-design evidence is not that the database uses many scalar types. It is that changing seemingly innocuous details changes identity, query visibility, permitted optimizer rewrites or whether a retried write happens twice.

1. Integer counter addition wraps; floating counter addition preserves IEEE rounding; checked statistics addition can fail. These three additions permit different transformations.
2. LWW winners are selected by priority and **encoded bytes**, not semantic numeric or string order.
3. A schema-blind DateTime decode produced index entries in the wrong type range; the current code repairs that boundary explicitly.
4. Retrying a transaction requires stable random nonces, encryption output and allocated identities across attempts; ordinary memory ownership does not provide this.
5. A transaction cannot commit while an iterator still owns its engine handle. A database's resource protocol is stricter than merely avoiding a dangling pointer.

## 1. A map of the representations

| Layer | Observed representation | Consequence for a port |
| --- | --- | --- |
| Schema values | `NormalValue` enum in Rust; `NormalValue` interface in Go | Typed scalars, arrays, nullability, nested documents and schemaless JSON remain necessary |
| Local document values | `DFV\x01`, stable field IDs, field kind, priority, name and value bytes | This is not the network wire format; local migrations and wire compatibility are separate acceptance gates |
| Merge operands | `DM\x01` followed by an operand kind and payload | The engine must know the semantic merge operator and which logical parts it touches |
| Counter arithmetic input | Internal integer/float bytes in big-endian form | Do not pass the wire payload directly to an arithmetic kernel |
| Network counter payload | CBOR-encoded scalar inside a DAG-CBOR block | Decode according to the schema kind before constructing the internal counter delta |
| Index keys | Type markers plus order-preserving scalar encodings | Ordering by key bytes is an application codec contract, not general object ordering |
| Content-addressed blocks | Canonical DAG-CBOR, then CIDv1 / SHA2-256 | Map order, omitted fields, float encoding and CID presentation are observable |
| Presentation | JSON, RFC3339Nano dates, lower-case hex blobs | Formatting and non-finite-float errors are part of API compatibility |

Sources: [stored document format and field encoding](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/stored.rs#L1-L27), [merge operand format](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/merge/mod.rs#L1-L24), [CBOR-to-counter conversion](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/merge/merge_handler/counter.rs#L355-L414), [index key layout](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/keys/datastore/index_key.rs#L44-L65), [block identity](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/block.rs#L128-L147).

### Content identity is more exacting than value equality

`Block::new` sorts heads by the **CID string**, not raw CID bytes. Links are sorted stably by name and then CID text, preserving CID-text/name order. Empty heads and links become absent fields. The block encoder uses canonical map-key order, shortest integer forms, and CID tag 42 over a zero-prefixed byte string. A port which produces a valid but differently ordered CBOR map computes a different CID.

The current optimized encoder illustrates an appropriate language workload: it borrows the block, makes a sizing pass, allocates once, and writes a second pass through a tiny `Sink` interface. Other delta variants deliberately retain the general serializer. This is a useful case for cheap borrowed views and representation-compatible generic sharing; it does not require making the whole language's maps ordered or embedding a serializer in the compiler.

Sources: [block normalization](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/block.rs#L76-L111), [single-allocation encoder](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/block_encode.rs#L1-L11), [sizing and writing passes](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/block_encode.rs#L31-L59), [encoded tags and map layout](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/block_encode.rs#L96-L204).

The public DocID is a further transformation: UUIDv5 using the SDN namespace and the genesis CID's textual bytes, with a versioned representation. It is not interchangeable with a CID or the node-local `u64` document short ID. Nominal/domain types for these identities would prevent plausible accidental substitutions while still sharing the physical representation where appropriate. [DocID construction](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/doc_id.rs#L10-L46), [node-local key identity](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/keys/document.rs#L10-L38).

### Canonical documents are not arbitrary serde roundtrips

Rust's `Document::to_cbor` sorts field names by byte length and then bytes and omits nil-valued fields. Go explicitly chooses canonical CBOR and RFC3339Nano time formatting. Consequently `{field: null}` and an absent field have the same canonical document encoding at this boundary. That does **not** imply that the language should globally equate absent input, explicit null, an empty array and a deleted field.

Sources: [Rust document CBOR](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/document.rs#L394-L428), [byte-based key comparator](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/encoding.rs#L502-L510), [Go CBOR options](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/client/document.go#L44-L56), [Go patch export retains only dirty fields](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/client/document.go#L1037-L1051).

There is a particularly useful counterexample to exact-integers-everywhere: for the **schemaless JSON** value path, Rust intentionally converts every JSON number to `f64` before CBOR encoding, matching Go's JSON model and thus DocIDs. Typed document integers use another path. The distinction must survive inference: selecting a wider or mathematically more exact representation must not silently change a codec's accepted domain or bytes. [JSON-to-CBOR numeric rule](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/encoding_cbor.rs#L269-L304).

## 2. The numeric model must carry operation semantics

### Three additions, three sets of laws

| Operation | Actual code | Reordering/folding that preserves behavior |
| --- | --- | --- |
| Int64 counter | `wrapping_add` | Associative/commutative modulo 2^64; duplicate application still changes the result |
| Float32 / Float64 counter | Addition at the declared precision | Preserve the specified operand order/grouping; generic reassociation changes results |
| Full-text statistics | Checked i128 addition | Preserve failures as well as successful results; regrouping may hide an overflow |

This is not a theoretical concern imposed on an otherwise generic API. `DefraMergeOperator::partial_merge` only folds document operands containing LWW and Int64 fields. It refuses floating counters and checked statistics. The comment explicitly explains that early folding could change rounding or hide an overflow against a later base. [Arithmetic and partial-fold rules](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/merge/mod.rs#L122-L208).

For example, folding the increments `1e20` and `-1e20` to zero before adding a base of `1.0` gives `1.0`; applying them sequentially to that base gives `0.0`. The existing regression explicitly checks the sequential result and refuses the early fold. The checked-in test is evidence of intended behavior, not evidence this study executed it. [Float-fold regression](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/merge/tests/values.rs#L22-L35).

The source explicitly warns that floating counter addition is non-associative and different replica merge orders can produce different values. A language type named `CRDT` cannot make that property true. Likewise, parallel execution of independent documents does not authorize reassociating updates to one floating counter. [Convergence warning](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/crdt/src/counter.rs#L27-L46).

**Vive implication:** retain explicit modular, checked and approximate arithmetic contracts; keep conservative compiler transformations by default. An optional library-supplied law witness may authorize a reduction implementation, but an ordinary `+` or user-defined `merge` must not gain associativity from its spelling. Changing optimization profiles must preserve failure behavior. Do not require a global theorem prover before ordinary compilation: define a small trusted primitive set and let libraries provide audited algorithms around it.

### Floating bits, index equality and API equality differ

Index encoders collapse both signed zeros to one key and all NaNs to a marker, with NaN sorting first in either direction. Other negative floats invert their bits to obtain lexicographic order. JSON conversion rejects non-finite values. These are separate observations of the same possible scalar; no single built-in `Eq`/`Ord` combination supplies all of them. [Index float encoding](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/encoding/float/mod.rs#L13-L42), [Float64 encoding](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/encoding/float/mod.rs#L85-L114), [JSON non-finite rejection](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/encoding.rs#L464-L480).

The query comparator itself is also application-specific. Mixed numeric equality uses an epsilon test; numeric ordering converts through `f64`; string comparisons may recognize RFC3339 dates; null ordering is asymmetric between a stored value and a filter value. A planner must not substitute ordinary host-language ordering or assume this comparator is a total order. A hash-join or memoization optimization must first establish the equality/hash law it requires. [Query comparison semantics](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L9-L100).

### Time is a domain and a codec, not a machine integer alias

Dates encode to untagged CBOR strings. A schema-blind decode returns `String`; the current code retypes DateTime fields before indexing. Its source records the failure mode: reindexing otherwise produces string markers and dates disappear from date-range and cursor queries. This is direct evidence for passing schema/type information through decode boundaries, rather than assuming every roundtrip preserves nominal meaning. [DateTime retyping](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/encoding.rs#L311-L336).

The ordered time codec stores seconds and sub-second nanoseconds separately. One i64 nanosecond count would restrict the date range to approximately 1677–2262. It requires a remainder below one billion. Rust's date library accepts leap seconds that Go rejects, so the adapter rejects them before they can alias in an index. This is a useful domain-directed inference case: `UnixSeconds`, `SubsecondNanos`, and `DateTime` may share primitive operations without being interchangeable. [Time codec](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/encoding/time.rs#L10-L64), [Go-compatible leap-second boundary](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/rfc3339.rs#L1-L29).

## 3. Nullability and dynamic values belong at the right boundary

Rust's enum distinguishes non-null scalars, nullable scalars, arrays, nullable arrays, arrays with nullable elements, nested documents and schemaless JSON. Go expresses the same family through an interface plus typed option wrappers. The database needs dynamic values because schemas and queries arrive at runtime; that does not require every local variable or every specialized inner loop to be boxed or dynamically typed. [Rust value family](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/normal.rs#L12-L117), [Go value interface](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/client/normal_value.go#L19-L55).

The right candidate language mechanisms are closed tagged unions, parametric containers/options and exhaustive case analysis. Representation sharing should be a compiler choice subject to layout and operation contracts. A dynamic schema value can be a library ADT; it need not be a privileged language runtime object.

Two database-specific null rules must remain library rules:

* An LWW nil field stores no value bytes, but its priority survives. `StoredDocument::materialize` omits the nil value while the underlying record retains CRDT ordering state. Dropping the priority with the payload could resurrect an older value. [Local tombstones and materialization](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/stored.rs#L30-L63), [merge and priority retention](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/stored.rs#L278-L327).
* A unique composite index with **any** nil component uses a non-unique key layout, allowing multiple documents. Therefore “unique index” alone does not imply at-most-one-row cardinality. The planner also needs the non-null fact. [Unique index nil behavior](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/index/unique.rs#L86-L118), [write and iterator semantics](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/index/unique.rs#L129-L187).

The local `stores_same_lww` compares what values store, not their enum variant, because an empty typed array can return as an empty JSON array after the type-erasing codec. Thus semantic equality, stored-value equality and source-type equality are deliberately different interfaces. [Stored-value equality](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/src/stored.rs#L38-L44).

## 4. Transactions expose effect and resource requirements

### Retried code is not ordinary one-shot code

The datastore transaction closure may run more than once. Its documentation requires effects outside the transaction to be prepared before it. The source implements this distinction concretely:

* Allocated document short IDs are memoized by statement ordinal, so retries use the same identity and find the same prepared KMS inputs.
* Counter update nonces are randomly generated once per prepared request and reused across re-entry.
* Encryption caches the first randomized ciphertext for the same key/plaintext request, so a later remote-signature suspension does not change the content being signed.

Sources: [retriable transaction facade](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/datastore/src/transact.rs#L1-L39), [stable allocated identities](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/write/doc.rs#L131-L164), [stable counter nonce](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/block/builder/write.rs#L506-L536), [stable randomized ciphertext](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/block/builder/mod.rs#L162-L185).

**Vive implication:** the language should distinguish a replayable transaction body from arbitrary external effects, or at least make those capabilities explicit in the library interface. A small effect summary is sufficient to reject accidental network/RNG/clock effects from a retry body. The exact memo key and logical-request identity belong to the database library. A retry combinator must not claim exactly-once external effects merely because it owns its captured values.

The function named `compute_document_blocks` is described as pure, but optional encryption calls a randomized AES helper unless supplied prepared inputs. Source annotations and module names are not evidence of purity; the compiler's effect system must follow called capabilities. [Compute entry and encryption branch](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/block/builder/compute.rs#L18-L35), [randomized encryption helper](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/block/builder/mod.rs#L125-L128).

### Counter idempotency is durable state, not an arithmetic property

Adding a delta twice adds it twice. A nonce makes an update distinguishable; it does not make addition idempotent. The merge handler checks a durable applied key, applies the counter change, and writes the marker in the same transaction. Read failures remain retryable rather than being interpreted as “not merged.” A standalone arithmetic port must retain this boundary. [Merge status errors](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/merge/merge_handler/counter.rs#L3-L11), [apply-once transaction](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/merge/merge_handler/counter.rs#L260-L293), [duplicate-application test intent](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/crdt/tests/property_tests.rs#L499-L540).

A linear ownership proof can prevent two local consumers from using one live token; it cannot by itself recognize the same network block after a process restart. The application still needs durable identity, a storage transaction and recovery rules.

### Snapshot reads, validated reads and hints are different effects

Read-only transactions pin a snapshot without opening a validating write transaction. A write transaction can use `get_parts(key, parts)` to validate only the fields on which its decision depends. An empty part set explicitly requests an unvalidated hint and must not decide authoritative state. The merge operator's `touches` implementation is the other half of this contract. [Snapshot construction](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/transaction.rs#L70-L94), [projected read contract](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/corekv/traits.rs#L57-L63), [write footprint](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/merge/mod.rs#L151-L164).

The current test corpus explicitly allows disjoint field updates to commit while rejecting a stale decision that depended on the modified field. This is valuable for a future effect/region model, but the first Vive compiler should not infer a distributed transaction's conflict policy from ordinary mutable aliases. Keep `SnapshotRead`, `ValidatedRead`, and `HintRead` as explicit storage API capabilities. [Projected-read behavior test](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/merge/tests/documents.rs#L215-L260).

### Owning bytes and owning the right to commit are separate

`get` and `get_parts` return `Bytes::from_owner(DbSlice)`: a zero-copy result retains the engine-owned slice. An iterator retains the transaction/snapshot handle in an `Arc`. Commit consumes the transaction and uses `Arc::try_unwrap`; it returns an error if an iterator is still open. This is a concrete argument for scoped loans and resource-state transitions which know when all dependent cursors have ended. It is also a counterexample to treating “cloneable immutable view” as costless: it can prolong snapshot retention and prevent commit. [Zero-copy reads](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/transaction.rs#L198-L223), [iterator ownership](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/transaction.rs#L252-L260), [commit ownership check](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/transaction.rs#L335-L359).

The iterator targets 256 KiB pages and 1,024 entries, rather than materializing a range. That is evidence for bounded streaming as a design goal; it is not proof of a 256 KiB whole-query bound. A single large entry, caller-retained `Bytes`, sort/group state and concurrent queries also consume memory. [Page design](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/iterator.rs#L1-L41).

Once the engine commit succeeds, subsequent post-commit work must not turn it into a reported failed write. The code makes that state transition explicit. A language error-propagation operator must preserve this distinction rather than treating every later `Err` as rollback-safe. [Durable commit boundary](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/transaction.rs#L367-L385).

## 5. Core language versus database library

| Worth putting in Vive's general machinery | Keep in a DefraDB / storage library |
| --- | --- |
| Closed records/unions and exhaustive matches | `NormalValue`, schema interpretation and per-API null policy |
| Explicit arithmetic families and safe bit reinterpretation | Counter kinds, LWW ordering and merge-operand formats |
| Nominal/domain types with explicit conversions | DocID, CID, field ID and node-local identity rules |
| Borrowed byte/text spans, owned buffers and bounds-safe decoding | DAG-CBOR, ordered keys, JSON hex and date codecs |
| Scoped resource protocols and asynchronous finalization | Snapshot, cursor, transaction and applied-key protocols |
| Explicit/restricted capabilities on replayable closures | Prepared-input memo, KMS operations and retry classification |
| Optional code sharing controlled by representation and operations | Exact choice of materialized document/columnar layout |
| Target adapters and thread-transfer constraints | Regolith profiles, OPFS mounting and worker placement |

The current Rust storage layer uses Regolith on native and Wasm targets, with profile-specific options and an externally supplied filesystem for browser Wasm. `MaybeSend`/`MaybeSync` become no-ops on wasm32. This supports making scheduler and storage hosts replaceable; it does not justify a language claim that all threaded programs automatically run in browsers. [Storage profiles and OPFS seam](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/config.rs#L100-L155), [thread-bound adapter](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/thread_bounds.rs#L1-L41).

## 6. The next extraction after the planner

Prefer a pure scalar **ordered-key codec**, then a canonical block encoder, before moving storage transactions. These are narrower than a full CRDT but exercise capabilities the current scalar arithmetic frontend lacks: tagged values, floats, strings/bytes, borrowed input, bounded output and explicit errors. They can run inside the existing Rust process without migrating networking, storage, crypto or async executors.

A candidate interface, expressed as a semantic contract rather than final Vive syntax:

```text
encode_scalar_key(value: SchemaValueView, direction: SortOrder,
                  output: MutableByteSpan)
    -> Result<BytesWritten, EncodeError>
```

The call borrows input and output synchronously; Rust owns both allocations. The layout manifest fixes the scalar tag, signedness, float bit width, pointer/length fields, alignment and no-unwind policy. The output contract explicitly states whether insufficient capacity leaves output unchanged or returns a valid prefix. No Rust enum layout, trait object, `Vec`, `String` or future crosses the stable C boundary. Batch several values per call before making claims about FFI overhead. This design is proposed, not implemented.

Then port the fixed-shape block encoder or `StoredDocument::apply` as a pure borrowed-input/owned-output transformation. Keep Regolith's transaction and durable applied-marker logic in Rust until Vive can express their lifetimes and failure states. A fast standalone merge returning the right number is still not an integrated CRDT replacement.

### Required differential corpus

1. All integer codec width boundaries, signed extrema, ascending/descending order and composite-prefix boundaries.
2. Float32 and Float64 rounding, signed zero, subnormals, NaNs and infinities at the appropriate internal/API boundary; sequential counter order preserved.
3. `{}`, missing/nil fields, empty strings/bytes/arrays, nullable arrays and nullable elements; retain tombstone priority across materialization.
4. Unicode field names with different UTF-8 byte lengths, map insertion-order permutations, CID textual order and omitted empty link lists.
5. Exact canonical bytes **and** content IDs from independent Go fixtures; roundtrip-only equality is insufficient.
6. Typed DateTime after decode/reindex, offsets, fractional-second trimming, out-of-i64-nanosecond-range dates and rejected leap seconds.
7. Duplicate delivery before/after restart, concurrent delivery of the same CID and failures while reading/writing the applied marker.
8. Disjoint part updates, stale validated reads, hint reads and cursor closure before commit.
9. Every truncated local record, extra trailing bytes, malformed counts/kinds and duplicate field IDs/names. Test memory allocation against declared lengths before accepting external data.
10. Retry after random nonce/key/ciphertext generation and after an external prepared input; the logical request must retain identity.

The repository already has useful independent fixtures: [Go-generated document bytes](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/document/tests/document_tests.rs#L274-L320), [Go block bytes and CIDs](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/tests/block_tests.rs#L41-L112), [malformed local-record corpus](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/merge/tests/documents.rs#L299-L311). Reuse the oracle side independently of candidate code; do not generate expected bytes with the encoder being tested.

## 7. Scope and evidence limits

The current Rust pin is newer than Vive's historical `53981f6b...` baseline; the Go pin matches Vive's recorded Go baseline. Historical scalar measurements and old binary sizes should not be relabeled as measurements of this source. The current Rust metadata pins its compatibility target to Go `53f0e76a3` and its FFI client corpus separately to `c4b4e2c623b8c25e22f7972370bf2ffdcdfd30d1`. The cloned current Go HEAD is therefore a useful source comparison, not automatically the exact compatibility oracle. [Compatibility pins](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-version/src/lib.rs#L3-L26).

This study inspected the real implementation and tests; it did not run Go/Rust parity, reopen/crash tests, or a candidate storage port. It establishes requirements and testable extraction seams. It does not establish current full parity, a cross-platform acceptance result, a throughput gain or a deployment-size reduction.
