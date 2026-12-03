# The Regolith boundary: what a Vive port must preserve

Research observation, 2026-10-25. Regolith is inspected at the exact revision selected by current DefraDB.rs, `3c3607082c96c84c33a4afef0c7ceb981edfaf54`; DefraDB.rs is `76e33a06a85d4e5108a59f2aac92070df70e51de`. Source inspection only: no engine tests, target builds, or benchmarks were run for this memo. References below are commit-pinned. Proposed types and APIs are design sketches, not implemented Vive features.

## Main conclusions

1. **Keep Regolith and its Rust adapter behind the first Vive planner port.** It owns MVCC, validation, retry, append allocation, cache-miss suspension, commit publication, durability and callback completion. Replacing plan selection does not require replacing any of these mechanisms.
2. **A transaction is not synonymous with serializability.** `DefraLevel` deliberately relaxes validation. In particular, ordinary scan phantoms are possible. A library API must express whether an operation observes a snapshot or makes a decision whose predicate must still hold at commit.
3. **Memory ownership and storage-dependency ownership are distinct.** A borrowed byte view can be memory-safe while a decision made from it is invalidly omitted from the transaction read set. `get_parts` exposes this distinction directly.
4. **Dropping the observer does not withdraw a submitted commit attempt.** The attempt can still settle as success, conflict or failure. Dropping its I/O queue can itself do work and wait for durability. One universal `drop cancels` rule cannot model these resources.
5. **Vive does not need to mandate Tokio.** The engine's asynchronous transaction API is polled by a caller-owned executor and an exclusive I/O queue; DefraDB's workers provide that host integration.
6. **Zero-copy does not imply zero retention.** Value slices retain a block or arena. Keeping a small value can keep a much larger storage allocation resident. Keys may require reconstruction even when values do not copy.
7. **Portability is a capability contract.** Browser worker storage and main-thread mirror storage differ in memory and durability. Bare-metal `no_std` is explicitly not supported by this engine revision.

## 1. The actual ownership boundary

The Defra adapter installs the engine's merge operator, prefix extractor, key classifier, listeners and transaction hooks. Its `RegolithStoreOptions::new` requests `DefraLevel` and immediate durability. A read-only query uses a snapshot; a writing transaction uses the engine transaction type. The adapter's comments are borne out by the concrete `Handle::ReadOnly(Snapshot)` and `Handle::Writable(Box<Transaction>)` representation. Boxing the larger write variant avoids charging every common read handle for its full size. [Adapter installation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/store.rs#L79-L100), [configuration](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/config.rs#L88-L125), [handle representation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/handle.rs#L5-L19).

The first language experiment should therefore have this shape:

```text
Rust query parsing + catalog/snapshot capture + index probes
    -> immutable, synchronous planner input
Vive pure selection / ordering / scan-description function
    -> owned scalar decision or caller-owned output buffer
Rust builds and runs existing plan nodes
    -> existing transaction, worker, Regolith and event machinery
```

This is a migration boundary, not an architectural claim that every planner action is pure. Index probes read storage and must remain in the Rust host until separately specified. Plan validity still depends on catalog and index lifecycle state.

## 2. Storage dependencies deserve a separate contract

At the inspected revision, `DefraLevel` extends repeatable-read behavior with carefully chosen relaxations. [Full definition](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction.rs#L785-L875).

| Operation | Actual engine behavior | Consequence for Vive |
| --- | --- | --- |
| Ordinary point read in a writing transaction | Validated by value; an identical rewrite need not conflict | Do not hard-code version inequality as semantic change |
| Blind merge | Concurrent operands can all commit; applied in commit order | Placement reduces contention but is not the source of correctness |
| Content-addressed key | Specialized checks rely on the declared content-addressing invariant | A codec/hash correctness obligation survives behind an apparently simple `put` |
| Log key | Ordinary writes are refused; append API allocates through the log mechanism | Model append as a distinct library capability |
| Plain scan | Records stretches but does not generally detect phantoms | A scan is not automatically a predicate lock |
| Validated range scan in a writing transaction | New changes in the consumed range cause conflict | Predicate reads must be explicit when they decide writes |
| Write-free optimistic transaction | Reads one snapshot; ordinary reads need no commit validation | A snapshot reader can have a smaller API and runtime representation |

`ScanCheck::Range` validates the consumed range, including early-stop position, rather than an imagined full range. Its documentation also explicitly exempts write-free optimistic `DefraLevel` transactions. Thus a blanket claim that every range scan is validated would be incorrect. [Range semantics](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/cursor.rs#L37-L85).

`get_parts(key, parts)` is especially informative for language design. It returns the whole value while telling commit validation that the decision depended only on the supplied part IDs. The caller must name every part used. A false declaration is memory-safe but can let a decision commit after the relevant data changed. The engine cannot infer that omitted dependence from the bytes. The implementation accumulates projected dependencies, widens to a whole-value read when required, and uses no validation record for an empty part set. [Projected read contract and implementation](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/projection.rs#L137-L165), [recording](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/projection.rs#L245-L278).

**Design proposal:** give ordinary application code typed projected readers that expose only selected fields, or have the library record dependencies when fields are accessed. Keep a privileged full-byte accessor for storage implementations. Do not promise general compiler inference of transactional dependence through arbitrary decoded values or foreign calls. A language's borrow checker cannot prove this property merely by proving byte lifetimes.

The key classifier is another library responsibility. Defra classifies only valid CID-prefixed keys as content-addressed; unknown and malformed keys remain ordinary. The safe abstraction should make it easy to use the correct classifier and codec together, without making Defra key prefixes language syntax. [Classifier](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/classifier.rs#L1-L30).

## 3. Replayable transactions and asynchronous ownership

`transact_async` takes an async mutable closure borrowing the current transaction. Each attempt gets a new transaction; closure error ends it, a conflict can rerun it, and cache misses suspend the current attempt. The return includes both the user value and a commit receipt. The API needs no particular runtime: the caller polls the future and its I/O queue. [Retry API](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/retry.rs#L325-L419), [actual loop](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/retry.rs#L270-L322).

That requires four distinctions in a usable language library:

- Suspending a read is different from restarting an attempt.
- Restarting an attempt is different from retrying an externally visible effect.
- Accepting a commit is different from delivering its completion.
- Cancelling the caller is different from undoing the commit.

The engine warns that work outside the transaction must occur before the retry call or be idempotent. Defra wraps this in a sealed retry capability whose operations cannot independently commit or escape the attempt; the adapter's higher-ranked closure signature ties each returned future to that call's transaction. That is a useful requirement for scoped async borrowing and explicit effects, not a reason to expose every Rust lifetime or trait to Vive users. [External-effects warning](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/retry.rs#L421-L444), [Defra retry adapter](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/retry.rs#L1-L49).

The adapter refuses to return a successful attempt with scoped I/O still active. It also checks that a commit has exclusive ownership of the transaction: an open iterator retains the same `Arc<Handle>`, so `Arc::try_unwrap` fails and commit returns a specific error. These are real invariants a later Vive library could enforce with scoped capabilities and an explicit end-of-iteration operation. They are not speculative defensive checks. [Attempt settlement](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/retry.rs#L123-L162), [commit versus iterator ownership](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/transaction.rs#L335-L387).

## 4. Completion is a resource protocol, not a boolean

The commit pipeline validates and orders writes, writes the WAL, and under immediate durability exposes them only after successful sync. A successful `CommitReceipt` contains a sequence that orders commits within one database epoch. It must not be retained as a globally monotonic sequence across `drop_all`, restore, or a new database. [Commit pipeline contract](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction.rs#L1898-L1928), [receipt scope](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/receipt.rs#L3-L25).

The `CommitTicket` is the decisive counterexample to a universal async-drop rule. It can deliver a conflict, engine failure or committed receipt; dropping it does not cancel the commit. Completion callbacks still run. If an I/O queue is dropped, pending commit sync work must be run or waited for so tickets obtain their actual outcomes. A queue is transferable but not concurrently pollable (`Send`, not `Sync`), and the thread that delivers completion also runs completion callbacks. [Ticket](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/io_queue/ticket.rs#L13-L42), [queue ownership and drop](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/io_queue/queue.rs#L25-L109).

An important source inconsistency limits the ticket comment: it says the commit is decided/written before the ticket exists, but `commit_nowait` also queues stalled and owed-validation attempts before any decision/write. The defensible guarantee is continued responsibility for the submitted attempt, not guaranteed success or prior durability. [Stalled attempts](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/nowait.rs#L181-L207), [owed validation/resubmission](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/nowait.rs#L369-L392). A receipt's sequence is not a unique durable attempt ID: a write-free commit reports its snapshot sequence, and epochs can reset it. [Receipt semantics](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/transaction/receipt.rs#L3-L25).

DefraDB's explicit owner removes a handle before awaiting finalization; it can abandon an end that has not begun when the caller disappears. A begun end may still land, and its fence is released after success or failure. Neither handle absence nor fence release proves rollback or licenses retry. [Owner handoff](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/owner/mod.rs#L280-L324), [actor settlement](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/owner/actor.rs#L120-L131). A reconciliation API needs an authoritative negative that excludes future late application. Vive's current modeled interface states this assumption explicitly; a concrete adapter must establish it rather than equating a missing handle with that answer. [Modeled settlement assumption](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Interface.lean#L105-L112). This refinement came from an independent Vive Core source trace, inspected against the pinned implementation; no timeout experiment was run.

**Design proposal:** distinguish an exclusive queue owner, a pending commit observation, and a committed receipt in library types. A pending observation may be deliberately detached only under a host-owned reconciliation/cleanup responsibility. The type's disposition contract must say whether abandoning observation cancels work, detaches work, or requires settlement. This policy belongs to the resource, not to all futures.

After durability, notification failure cannot turn a committed write into an uncommitted write. Defra's `PostCommit` reports failed/panicking hooks while leaving the commit outcome intact, and orders its event work by commit receipts. This is a concrete reason to keep the transaction result separate from notification or background-work results. [Post-commit behavior](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/post_commit.rs#L1-L13), [delivery](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/post_commit.rs#L57-L108).

## 5. The memory/performance lesson is ownership with retention accounting

`DbSlice` holds the owner of immutable bytes: an SSTable block, memtable arena, heap buffer or empty slice. It is safely shareable because those bytes remain immutable and the owner is retained. A small slice can nevertheless keep a large block or arena alive beyond cache eviction. Storage keys have a different constraint: prefix compression means a logical key may not exist contiguously and must be reconstructed. [Value ownership](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/slice.rs#L14-L35), [representation](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/slice.rs#L45-L81).

The adapter converts `DbSlice` into `Bytes` with `Bytes::from_owner`, preserving backing ownership without copying. Its scan pages have a byte bound as well as an entry bound: 256 KiB and 1,024 entries, with actual page sizing informed by observed entry sizes. A byte budget matters because one document may be much larger than another. [Read conversion](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/transaction.rs#L198-L223), [scan representation and bounds](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/iterator.rs#L1-L38).

**Design consequence:** Vive needs both borrowed spans and shareable owned byte views, explicit backing-owner lifetime, and a deliberate copy-to-compact operation. A compiler should not assume that replacing a copy with a shared view always improves peak memory. The first planner port can use synchronous borrowed spans; a future streaming executor must account for retained backing bytes, not only visible slice lengths.

## 6. Host portability changes guarantees

The engine makes filesystem capabilities explicit: hard links, directory sync, atomic rename, cross-process file locks, threads and durable sync. The options validator refuses immediate durability when the environment cannot provide durable sync. These properties are not implied by a target triple or by using Rust. [Capabilities](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/env/types.rs#L98-L128), [durability validation](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/options.rs#L1457-L1470).

| Host situation | Concrete behavior at this revision | Language-design lesson |
| --- | --- | --- |
| Native worker runtime | One engine I/O queue per worker/database; misses suspend tasks and workers poll queues between tasks | Offer a host/executor interface; no mandatory engine-owned scheduler |
| Browser Worker with synchronous OPFS handles | Storage can be accessed without holding the whole database in linear memory | A storage capability depends on the browser realm, not just `wasm32` |
| Browser main-thread mirror | Whole database is resident; durability arrives when `persist()` resolves | Expose explicit persistence and residency limits; do not label close as durable |
| WASI without threads | Filesystem exists but thread creation does not | Sequential engine operation is a valid capability profile |
| Bare-metal `no_std` | Explicitly unsupported; standard library, dependency and wait mechanisms remain | Treat MCU support as an additional engineering gate |

Defra's browser adapter downgrades the engine to eventual durability when the OPFS environment cannot honor sync. That is implemented behavior, not a promise that browser writes have native crash durability. [Defra OPFS open](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/store.rs#L122-L169), [OPFS strategies](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/env/opfs/mod.rs#L3-L59), [explicit portability limits](https://github.com/sourcenetwork/regolith/blob/3c3607082c96c84c33a4afef0c7ceb981edfaf54/src/portability.rs#L45-L96).

## 7. Minimal language commitments and acceptance work

For the first pure planner slice: records/unions, bounded integers with explicit arithmetic semantics, borrowed read-only spans, deterministic iteration, fallible capacity-aware output and a C-compatible synchronous call. No storage-specific syntax or async runtime is required.

For an executor slice: scoped resource ownership, owned immutable bytes, exclusive mutable cursors, local non-migrating futures, effect-limited callbacks, explicit cancellation/disposition policies and host-poll integration become necessary.

For a later storage rewrite: atomic memory ordering, pinned backing ownership, crash/durability capability APIs, transactional dependencies, replayable effects, commit-receipt ordering, failure containment and model-based concurrency tests are required. Those are substantial library/runtime mechanisms. A small language core does not make them disappear.

Acceptance should exercise actual boundaries rather than source-shape tests:

- Simultaneous writes to disjoint and overlapping projected fields; deliberately omitted dependencies must be rejected by the safe wrapper or exposed only through a privileged API.
- Phantoms inside a deciding range, early-terminated scans, and snapshot readers while writers commit.
- Dropped observation before/after commit acceptance, queue shutdown before/after sync, callbacks exactly once and in the documented order.
- Commit attempted with an open iterator; then close iterator and observe a valid commit.
- An external side effect across a retried transaction: verify it is memoized/prepared or explicitly idempotent, never silently repeated.
- Holding one small value across cache eviction and measuring retained memory; copying it should release the large backing owner.
- Native durability versus OPFS worker and mirror modes, including explicit persist failures and recovery.

These are proposed gates. The inspected repository already contains focused tests such as queue-close settlement, projected-read accumulation, validation-set equivalence and post-commit-hook failure. Their presence is evidence of intended behavior; this memo does not claim they were executed here.
