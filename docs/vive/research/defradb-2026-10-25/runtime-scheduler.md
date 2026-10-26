# Runtime, scheduling, cancellation and ownership

Source audit for the DefraDB → Vive design study, 2026-10-25. This memo is based on source inspection, not a fresh benchmark or executed test run.

Pinned sources:

- Rust: `sourcenetwork/defradb.rs`, `76e33a06a85d4e5108a59f2aac92070df70e51de`.
- Go: `sourcenetwork/defradb`, `a19570c8200a4e4d98fb572183157e828379cb98`.
- Vive local snapshot: `/root/code/vive-code-lang`, `24c01c056e8c6a5c406d775234351200fd46a930`.

## Findings that should change the language design

1. **There is no single “Defra scheduler.”** The query plan, request placement, worker executor, transaction mailbox, background recovery and P2P admission policies solve different problems. They should remain separate abstractions in Vive.
2. **The useful first runtime seam already exists in Rust.** `PooledExecutor` owns request placement while the query engine owns behavior. Pure request classification is a small experimental port; replacing the actual executor is a much larger undertaking.
3. **A future need not be transferable merely because its constructor is.** Rust transfers a `Send` closure to a worker and constructs the non-`Send` future there. Vive needs a distinction between moving a job to an owner and suspending a job on that owner; requiring all async state to be globally shareable would erase an important design advantage.
4. **Cancellation has several meanings, all in active use.** Some handles detach on drop, some stop on drop, some prevent only unstarted work, and a submitted commit attempt may settle after the caller gives up. One universal “drop cancels async” rule would misrepresent this database.
5. **Resource ownership outlives stack frames.** A cancelled commit can leave an owner that must finish and establish visibility. A byte-budget lease can travel with an event until its handler completes. These are direct applications for Vive’s resource protocols, not merely memory reclamation.
6. **Fairness and progress are separate from memory safety.** Completion and recovery capacity must remain available when admission is saturated. Pinning every task correctly does not prove the system can progress.
7. **Logical determinism is narrower than execution determinism.** Per-document and per-transaction ordering matters; total ordering across unrelated work generally does not. The first implementation must not promise scheduler determinism as a substitute for CRDT convergence or transaction isolation.
8. **Platform profiles change real behavior.** Native worker threads and browser-driven execution differ in transfer bounds, blocking options, and even query deadlines. A portable language must expose these capabilities, not silently erase the differences.

## 1. Name the scheduling layers accurately

| Layer | What the inspected code actually does | Consequence for Vive |
| --- | --- | --- |
| Query planning | Constructs compositional pull operators with lifecycle methods. | A pure or mostly pure plan builder is a good early port; it need not own threads. |
| Go `parallelNode` | Runs its children in a `for` loop; reorders DAG scans after producers because they depend on a document ID. | Do not translate a name into parallel execution. Make dependencies explicit before adding concurrency. |
| Rust request placement | Routes one-document writes by a document key and other requests by load; explicit transactions route through their owner. | Model placement as library policy over immutable request facts. |
| Rust worker execution | One local executor per worker, no migration of a started future; polls tasks and storage I/O hooks in bounded rounds. | Separate transferable messages from thread-local task state. |
| Explicit transactions | One worker and actor own a transaction for its lifetime; mailbox order determines request/finalizer order. | An owner handle is not a freely aliasable mutable transaction reference. |
| Storage transaction engine | Performs commit validation/conflict handling; request placement is not its correctness mechanism. | Preserve the storage engine’s isolation contract when changing routing. |
| Background index/recovery jobs | Durable records determine owed work; events are wake hints; bounded workers drain them. | A durable job obligation is distinct from a transient notification. |
| P2P event dispatch | Separate admission, recovery, completion and inline classes; overload rejection does not block the event drain. | Encode protocol progress classes in the scheduler library; avoid a universal FIFO policy. |

The Go distinction is particularly concrete. `parallelNode.Init` puts `dagScanNode` children last, because they read the document ID set by other children. `Next` then visits children sequentially and merges fields. It contains no goroutine creation. The comments describing potential parallel subgraphs do not override this implementation. [Go multi.go:89-164](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/multi.go#L89-L164).

The Rust worker loop takes an inbox batch, polls a runnable-task batch, polls the I/O hook between tasks, and fires timers. The task’s future is polled inside `catch_unwind`; a long poll is reported, not preempted by this loop. [Worker loop:101-136](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/run.rs#L101-L136), [task poll:191-225](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/local.rs#L191-L225).

### Request placement is an optimization, not transaction isolation

`request_target` identifies exactly one mutation field whose prefix is `update_`, `delete_`, or `upsert_` and whose `docID` is a scalar string, literal or variable. It sends that request to `Target::Key(document_key(...))`. Reads, creates, ID arrays, filter mutations, multiple fields, or unrecognized requests go to `LeastLoaded`. [Routing implementation:24-96](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/pooled/route.rs#L24-L96).

The key includes the collection spelling. GraphQL/REST can name a collection by name while P2P names it by ID, so two updates to the same logical document can legitimately select different workers. The code explicitly relies on storage validation regardless of placement. This rules out a design that treats worker affinity as sufficient proof that a document cannot race. [Routing explanation:32-38](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/pooled/route.rs#L32-L38).

A worker’s keyed queue permits one keyed task at a time and queues the rest in arrival order. Different keys may run concurrently. This is a performance mechanism that can avoid overlapping same-key work while preserving storage isolation for cases it cannot recognize. [Keyed queue:1-45](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/keyed.rs#L1-L45).

Even the same routing key is not a global exclusion proof. If its home worker is stuck, routing selects a same-node fallback; the monitor may move queued jobs but never moves an already-running future. Explicit owner jobs remain bound to their worker. A task still running on the old worker and a later task sent to a fallback must therefore remain safe through storage semantics. [Fallback routing:98-118](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/routing.rs#L98-L118), [monitor behavior:1-6,97-106](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/monitor.rs#L1-L106).

### Verify hops from code, not the wrapper’s overview

The pinned ordinary standalone-read path is:

```text
PooledExecutor.execute_prepared
  -> workers.run_on(pool, request_target, closure)
  -> QueryRunner.run_prepared
  -> TransactionRegistry.read_as
  -> Owners.run_anywhere
  -> local snapshot + query job
```

`PooledExecutor` bypasses a new placement when called on a worker. `run_on` likewise executes in place on a worker. For the snapshot path, `Owners::run_anywhere` checks `workers::on_worker()` and directly calls `make().await`; it only calls `place(LeastLoaded, ...)` off-worker. Thus this inspected path does not take a second worker hop. This is a source-level conclusion about this revision, not a measured latency result or a statement about every caller. [Pooled call:105-120](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/pooled/mod.rs#L105-L120), [read routing:336-359](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/executor.rs#L336-L359), [snapshot call:131-164](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/registry/lifecycle.rs#L131-L164), [owner shortcut:181-198](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/owner/mod.rs#L181-L198).

[Issue 2214](https://github.com/sourcenetwork/defradb.rs/issues/2214), opened October 23, describes the older double-placement path and proposes this very shortcut. Its open status does not establish that the pinned code still has the reported behavior. The report is useful evidence for measuring placements and admission slots, but the current implementation is the stronger source for what this baseline does.

## 2. The ownership split worth importing

`Pool::submit` requires a constructor `FnOnce() -> Fut + Send + 'static`; the constructed `Fut` need only be `Future + 'static`. The result is `Send`. The job crosses a thread boundary; its future is born on and remains on the worker. `spawn_local` similarly accepts a non-`Send` future and rejects calls off-worker. [Submission contract:314-360](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/mod.rs#L314-L360), [local spawn:81-100](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/mod.rs#L81-L100).

This is not equivalent to “send the future” and not equivalent to “every shared value is atomic.” Local executor state uses `Rc`, `RefCell`, and a task slab. Cross-thread state uses `Arc`, atomics, queues and signals. The language can preserve this division using an owner-region or executor-local capability rather than forcing the local representation through the most general shared type. [Local state:52-79](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/local.rs#L52-L79).

**Proposed Vive rule:** a job transferred into owner region `R` can construct and use `Local<R, T>` values there. A suspended local job cannot migrate to another executor. The transfer boundary checks captured values once; local borrows remain valid across suspension only under the owner’s exclusion rules. Values returned outside `R` must satisfy the appropriate transfer requirement. The mechanism should be a general type/effect rule; “thread-per-core” is the first library instance, not syntax built into the language.

The ABI must preserve this constructor/future distinction. A Rust host should enter a synchronous Vive planning function on its own worker, or poll a Vive-owned state machine using generated adapter functions. Passing a raw Rust `Future`, `Waker`, `Pin<Box<dyn Future>>`, trait object or closure layout across an independently compiled ABI is not necessary for the first port.

### Request context should be an explicit value

Rust’s `RequestContext` contains identity, DAC bypass, encryption/signing configuration, batch session, creator and bearer context behind an immutable shared allocation. Production requests carry it as an argument or inside a request/handle. Ambient/thread-local behavior is test-only unless the explicit `ambient` feature is enabled. [Request context:1-12,22-61](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/request_context.rs#L1-L61).

This design addresses a real async problem: two requests interleaving on one worker must not borrow each other’s authority. In Vive, effects can declare which authority a function needs, but they should resolve to explicit capability values in the checked IR. A global “current user” should not be inferred from whichever OS thread is polling the future.

Go illustrates why the capability and its dynamic container must be distinct. Its transaction context also marks a top-level transaction lock as already held, to prevent recursive public API calls from re-locking a non-reentrant mutex. Copies of a transaction wrapper share the underlying transaction but change whether commit/discard is permitted. [Go transaction context and lock:28-129](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/txn.go#L28-L129), [wrapper and finalization:132-201](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/txn.go#L132-L201). A Vive port should express “borrow transaction operations” versus “own finalization” directly instead of reproducing an `explicit` boolean that turns finalization into a no-op.

## 3. Cancellation is a resource protocol

| Existing handle or operation | Drop/timeout behavior in inspected Rust | Required semantic distinction |
| --- | --- | --- |
| `workers::Completion<T>` | Dropping lets task continue and discards output. | Detached result ownership. |
| `CancelOnDrop<T>` | Prevents a job that has not started; a running job completes. | Cancellation is conditional on phase. |
| `workers::timeout` | Drops the wrapped future when its timer wins. | Local suspension is cancelled; children may have their own policy. |
| `edge::Task<T>` | Drop detaches; deadline aborts asynchronous task; started blocking work continues. | Async abort and uninterruptible host work differ. |
| `edge::Service` | Drop requests stop; `stopped()` also awaits the end. | Stop request versus observed completion. |
| `TransactionGuard` | Drop abandons registry entry; in-flight users may delay release. | Finalization authority separate from observer IDs. |
| Explicit commit | Before owner starts, abandonment can discard it; after start, commit may land even if caller stops waiting. | Unknown outcome with an outstanding owner/fence. |
| Background abort callbacks | Can be spawned to run after a synchronous drop/discard. | Cleanup obligation moves to a new task. |

Evidence: [Completion and cancel-on-drop:156-212](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/completion.rs#L156-L212), [timeout:87-128](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/deadline.rs#L87-L128), [network task/service:16-29,83-154](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/edge/src/task.rs#L16-L154), [transaction guard:9-23,114-151](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/txn/guard.rs#L9-L151), [deferred callbacks:384-429](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/corekv/callbacks.rs#L384-L429).

### A cancelled commit is not an aborted commit

Rust’s explicit-transaction owner removes a transaction from its table before queuing finalization. The finish path distinguishes whether work has begun. If the caller gives up after finalization begins, a fence remains until the owner has settled the outcome. New reads/transactions wait for outstanding fences until the handed-off attempt settles. Settlement can be success or failure; the fence does not promise commit success. A missing handle or released fence is not authoritative evidence that retry is safe. [Owner finish:280-310](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/owner/mod.rs#L280-L310), [fence protocol:1-35](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/fence.rs#L1-L35), [fence state transitions:113-172](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/fence.rs#L113-L172).

The relevant Vive public outcome is conceptually:

```text
commit(take Txn) -> Committed(Receipt)
                  | Aborted(Reason)
                  | Pending(CompletionOwner)
```

This is proposed notation, not implemented syntax. `Pending` must not be discardable as an ordinary error if doing so loses the only reconciliation or completion obligation. “Exactly once” cannot be manufactured by a type system if the host cannot reconcile an unknown result. The current Vive systems core’s lost-acknowledgment protocol has the right shape, but proving that model does not prove this particular Rust transaction adapter correct.

### Async close remains a separate proof obligation

The query engine has an explicit `close_after(plan, outcome)` helper because `Drop` cannot await plan cleanup. It closes on normal completion and returned errors; primary errors win over teardown errors. [close_after:1-28](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/plan_drive.rs#L1-L28).

A timeout wraps the whole execution future, and its timer drops that future. Source inspection alone therefore does **not** justify the claim that every asynchronous plan close is awaited on cancellation. Synchronous destructors and transaction owner cleanup may still release underlying memory/storage; those are different guarantees. A port needs a targeted cancellation test at every suspension around start/next/close, with a plan whose close has an observable obligation. [Timeout wrapper:21-63](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/executor.rs#L21-L63), [whole execution deadline:393-474](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/executor.rs#L393-L474). This is a validation gap identified by the audit, not a reproduced leak claim.

There is concrete transactional recovery around such a dropped statement: registry `run_as` calls `owned.after_request()` after the deadline wrapper returns, and `after_request` rolls back an unfinished statement savepoint once it can regain sole ownership. That supports rollback behavior; it does not itself demonstrate that every plan-specific asynchronous close ran. [Registry deadline/recovery:99-114](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/registry/lifecycle.rs#L99-L114), [statement recovery:90-145](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/txn/registry/owned.rs#L90-L145).

For Vive, make an asynchronous cleanup obligation explicit: either cancellation enters a checked cleanup continuation, or ownership transfers to a cleanup task whose completion is tracked. A universal synchronous destructor cannot express both operations honestly.

## 4. Retryable transactions need an effect boundary

The transaction owner runs statement work where the transaction lives. An external embedding, KMS key or ACP decision is not fetched while that statement is open. The statement returns `NeedsInput`, is undone, the caller resolves the input at the edge, and a new attempt uses a memo. [Transaction turn:1-10,61-105](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/turn.rs#L1-L105), [statement open/end:108-153](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/turn.rs#L108-L153).

That is evidence for a replay-safe effect boundary, not for forbidding every await in a transaction. Storage I/O can still await on the owner. External requests can be prepared or represented as explicit inputs. Transaction-capable local ACP providers participate in the transaction; external ACP answers are memoized using the exact identity, permission, policy, resource, document and bearer request. [ACP prepared-input path:177-233](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/txn/context.rs#L177-L233).

**Proposed effect distinction:** `TxnRead/TxnWrite` and repeatable computation can execute in an attempt; `Network`, `Clock`, `Random`, `Publish`, and external mutation must be either prepared once, tied to an idempotency/reconciliation protocol, or deferred after commit. Do not infer that calling a function named `read` is replay-safe: an authorization lookup or network request can observe changing external state. Conversely, do not make host language futures the effect classification—the API contract supplies it.

## 5. Boundedness and progress must be end-to-end

### Admission counts both work and resident input

Workers have item and byte budgets, not only a task count. `Submit.bytes` allows charging request bodies instead of merely the closure’s inline size. The default charge is `size_of::<F>()`, which does not include all heap data reachable through a captured pointer. The charged byte count is also clamped to the worker’s byte capacity so an oversized job can occupy the budget alone. These are useful admission controls, but not a theorem that total heap use is bounded by the configured bytes. [Submit fields:62-70](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/mod.rs#L62-L70), [default charge:343-359](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/mod.rs#L343-L359), [admission:230-255](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/shared.rs#L230-L255).

`Admitted` is retained in task metadata until that task ends. A resource type whose drop returns a permit is a good mechanism; the language still needs the application to supply a truthful resource charge. Compiler inference from pointer size would be wrong.

### Async syntax does not imply a yield or a hard deadline

`OrderByNode` loads a group through async `next` calls, then runs a synchronous `Vec::sort_by`. A source future that is immediately ready can also keep a pull loop inside one poll. The deadline wrapper polls the body first, then the timer. Consequently, an overlong non-yielding body cannot be safely interrupted by this mechanism and may return before the wrapper next observes its elapsed deadline. [Ordering implementation:61-95](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/orderby.rs#L61-L95), [poll order:114-128](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/deadline.rs#L114-L128).

The workers library already offers an explicit work budget that yields after a number of units. Its existence does not prove every query operator uses it. A Vive async implementation should distinguish potentially-suspending calls from guaranteed cooperative checkpoints; explicit row/byte/page budgets or chunked algorithms can bound responsiveness. Hard preemption of arbitrary foreign code is a different platform capability. [Budget mechanism:33-75](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/yield_now.rs#L33-L75).

### P2P must keep the completion path open

The P2P dispatcher has capacities 32 admission jobs, 8 recovery jobs, 8 rejection jobs and 16 completion jobs. Those are source constants at this revision, not recommended universal defaults. Recovery has its own reserve so recovery needed to finish work cannot sit behind saturated intake. Rejection writes are bounded separately because the remote peer may never read its rejection. [P2P classification/capacities:26-102](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/event_dispatcher.rs#L26-L102).

The dispatcher tries admission without waiting, spawns saturated responses through rejection slots, drops excess rejection work, and continues draining other classes. It retains an event lease until its handler returns. On shutdown it aborts tasks and then drains their joins. [P2P dispatch:213-324](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/event_dispatcher.rs#L213-L324).

Separate bounded lanes prevent a full completion class from blocking new request/recovery/inline events. Across lanes, sequence numbers preserve non-overlapping send order among eligible events; overlapping sends have no specified mutual order. The completion lane may temporarily be excluded while its workers are full. This is a constrained partial order with progress rules, not a deterministic global scheduler. [Queue contract:1-7](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/dispatch_queue.rs#L1-L7), [lane dequeue:190-221](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/dispatch_queue.rs#L190-L221).

**Language implication:** algebraic event types and exhaustive pattern matching help prevent adding a new event without a scheduling classification. The policy itself belongs in a library. An ownership-safe FIFO is insufficient to prevent a protocol deadlock when a request waits for a completion queued behind a full set of such requests.

Lens provides a second concrete progress counterexample. A run-to-completion transform acquires all of its module permits at once, preventing partial acquisition while waiting for the remaining permits. A streaming transform deliberately takes no such permit: it may wait on a source which itself requires a Lens invocation, so a held outer permit can deadlock the source. [Lens permit contract:41-50](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/sandbox.rs#L41-L50), [all-at-once acquisition:114-125](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/shared.rs#L114-L125). This motivates a library distinction between a CPU execution permit and a suspended streaming computation; treating them as one generic resource would encourage the wrong lifetime.

Its stage channels are charged in bytes, since document sizes vary. A document larger than the nominal one-megabyte channel limit is allowed through alone, and the charge is capped. Thus “bounded channel” again means a declared admission policy, not an absolute bound on the largest input. [Lens stage channel:1-60](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/call/channel.rs#L1-L60).

### Backpressure policy is observable

Go’s channel bus puts commands into one bounded channel and synchronously forwards publications to subscribed bounded channels. The `Publish` comment says “Non-blocking,” but its send at line 87 has no nonblocking `select`; the constructor and implementation establish that it can block. [Go bus:61-88](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/event/channel_bus.go#L61-L88), [forwarding:139-177](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/event/channel_bus.go#L139-L177).

Rust tries each subscriber send and counts drops when a channel fills. It exposes the loss counter; consumers are told to resync. The raw bus has no cursor/replay API. A separate current-state observer coalesces document revisions and explicitly invalidates on overflow. [Rust behavior contract:8-29](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/events/src/lib.rs#L8-L29), [actual send:259-301](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/events/src/channel_bus.rs#L259-L301), [consumer loss observation:109-122](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/events/src/subscription.rs#L109-L122).

Vive should not collapse reliable queues, lossy notifications, latest-state channels and durable logs into one undocumented `Channel<T>`. These may share implementation code while retaining different APIs and effects. A notification loss can be recoverable when durable state is authoritative; it cannot silently become acceptable for transaction receipts.

Go’s background indexer demonstrates the distinction. Index state records—not wake events—are the source of truth. A full local task queue defers work, releases the in-flight guard, and a later drain derives it again. Running tasks are tracked so shutdown waits before closing storage. [Indexer contract:28-76](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/index_worker.go#L28-L76), [shutdown behavior:114-139](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/index_worker.go#L114-L139), [full-queue deferral:233-262](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/index_worker.go#L233-L262).

## 6. Portability must describe execution capabilities

The Rust workers library documents a one-worker driven mode for WASM. `Pool::driven` is explicitly for WASM/single-core embedding. Native execution can place worker threads, storage compaction and blocking work separately; the browser has no native thread on which a synchronous caller can wait. [Workers surface:1-8](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/lib.rs#L1-L8), [pool modes:1-10](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/mod.rs#L1-L10), [full-queue native/browser distinction:128-158](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/detached.rs#L128-L158).

`MaybeSend` and `MaybeSync` require native `Send`/`Sync` but become no-op traits for wasm32. Query deadlines also explicitly run without a deadline on wasm32 in `within_deadline_on`. [Conditional traits](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/thread_bounds.rs#L1-L41), [deadline branch:38-52](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/executor.rs#L38-L52).

**Proposed target manifest:** `threads`, `local_executor`, `blocking_wait`, `monotonic_clock`, `storage_io`, `network`, and any host callback contract should be explicit capabilities. A library may offer an asynchronous browser implementation and a blocking native adapter, but the manifest must not advertise identical deadline or cancellation semantics when the actual implementation differs. A single-threaded target can safely accept local values forbidden at a native cross-thread boundary; that need not weaken the native rule.

Avoid making NUMA placement or core counts source-language primitives. They are useful, optional runtime policy. Preserve a small runtime-free synchronous profile for planner/codec kernels, and attach worker/storage/network adapters only when the application asks for them.

## 7. What this validates about existing Vive—and what it does not

The current Vive systems core already models distinct owners, grants, terminal obligations, bounded FIFOs, transfer, cancellation and uncertain external settlement. Its theorem covers every finite schedule in its modeled machine. Its documentation explicitly does not claim general deadlock freedom or that an external peer eventually responds. `/root/code/vive-code-lang/core/DESIGN.md` and `core/README.md` are consistent with the requirements above.

The application still demands work beyond that core:

- General typed aggregates, sum types and borrowed views usable by a real planner, with region relationships preserved in generated adapters.
- A verified or well-tested lowering for local async state machines; a proof about modeled primitives does not prove arbitrary Rust callback integration.
- Runtime interop that preserves the difference between transferring a constructor and transferring already-pinned state.
- Async finalization/cleanup ownership, with an explicit policy at cancellation boundaries.
- A clear relationship between resource safety, bounded admission, fairness, lock order, protocol progress and durability.
- Effect summaries that separate replayable database attempts from external side effects and post-commit work.

The model can reject use-after-finalization while the host still violates “callback exactly once” or “wake after registration.” Those adapter promises must be independently checked.

The existing proposed Vive runtime already says that pure kernels import no scheduler, cancellation is cooperative, and safe memory access is not deadlock freedom (`docs/vive/08-parallelism.md`, `docs/vive/06-language-specification.md:103-129`). The source evidence supports keeping that direction. It sharpens the remaining design choices: distinct handle dispositions, owner-local futures, explicit loss policies, and cancellation outcomes richer than a Boolean.

## 8. Recommended staged port

### Stage A: pure placement classifier, as an interop exercise

Keep Rust parsing/AST ownership and expose a compact validated request descriptor to Vive:

```text
RequestFacts = Read
             | Create
             | SingleDocumentWrite { collection_bytes, document_id_bytes }
             | OtherMutation
Routing = LeastLoaded | DocumentKey(u64)

choose_route(borrow RequestFacts) -> Routing
```

This is a proposed test interface. If Vive does not yet implement the exact hash algorithm, return `SingleDocument` selection and let Rust derive `document_key`; do not quietly change routing keys. The host can preserve all current placement and transaction behavior. This is small enough to test cross-language ownership, sum types, byte spans, deterministic numeric operations, and ABI layout before importing async.

It is **not** a meaningful proof of database performance or a full query planner port. The classifier is a useful integration milestone but insufficiently rich as the main language acceptance workload.

### Stage B: a plan construction or rewrite slice on the existing worker

Move a deterministic, allocation-bounded planner slice into Vive. Rust creates/owns the request, resolves schema and authority inputs, invokes the Vive function synchronously on the existing worker, consumes a returned owned plan buffer or visitor result, and continues using its current executor. This evaluates real tagged trees, schema IDs, collections, ordering and error surfaces without simultaneously changing scheduling and storage.

Prefer a plan arena with stable indices and length-delimited UTF-8/byte spans at the ABI. Borrowed input lasts only for the call. An owned output has one allocator-specific destruction entrypoint. Do not expose Rust `Vec`, `String`, enums with unspecified layout, trait objects, or future layouts as C structs by assumption.

### Stage C: one pull operator with explicit suspension and cleanup

After the language can express the operation, port a scan/filter/projection operator as a state machine hosted by Rust. Its interface can initially be:

```text
poll_next(take OperatorState, borrow InputAvailability)
  -> Row(OperatorState, RowView)
   | NeedInput(OperatorState, InputRequest)
   | Done(Closed)
   | Error(Closed, QueryError)

cancel(take OperatorState) -> Closed | CleanupPending(CleanupOwner)
```

Again, this is pseudocode describing ownership, not a proposed final syntax freeze. A `RowView` must carry the storage/page lifetime; the host cannot retain it after the next step or closing its source unless it acquires an owned copy. Rust continues driving wakes and I/O. This permits meaningful validation of Vive’s async resource design while keeping the networking runtime out of the first application deployment.

### Stage D: scheduler policy and runtime internals only after evidence

Once native/browser poll adapters work, compare one scheduler policy—such as keyed admission or bounded class dispatch—under identical host workloads. Reuse Rust primitives initially. Replacing task slabs, wake queues, thread parking, timers, panic containment and storage I/O hooks together multiplies the trusted surface without first demonstrating a benefit.

## 9. Acceptance experiments required by the evidence

These are proposed tests and measurements, not runs performed during this audit.

| Case | Observable oracle |
| --- | --- |
| Same transaction, two concurrent requests plus commit | Request/finalizer order agrees with owner mailbox; no mutable transaction alias escapes. |
| Same document key vs same logical document named differently | Same-key serialization works; cross-key races remain correct through storage validation. |
| Drop before queue admission, after admission, before start, after start | Captures, permits and outputs have exactly one owner; expected phase-specific execution behavior holds. |
| Cancel commit before start, during commit, after durable commit before reply | Outcome is aborted/committed/pending according to the host; subsequent reads respect the visibility fence. |
| Timeout in start, next and async close | Every required finalizer either completes or yields a tracked cleanup owner; no “returned error” test is used as a cancellation substitute. |
| Queue full with requests awaiting replies | Completion and recovery classes still make progress; high-water marks stay within configured limits. |
| Subscriber stalls or disconnects | Selected delivery policy is observed; lossy stream reports resync, reliable receipt path does not discard silently. |
| Long CPU operator and a ready short query | Measure short-query tail latency and timer lateness; do not infer fairness from a bounded number of polls. |
| Worker panic and destructor panic | Other tasks retain progress; completion and permits settle; unwind never crosses the FFI boundary. |
| Browser event loop and native worker implementation | Same logical outputs; separately report unavailable timeout/blocking semantics. |
| Allocation retained by page/view/result | Resident-memory peak counts pages, owned results, queued bodies and callbacks, not only task closure size. |
| Shutdown while callbacks or storage work remain | Storage outlives the work that uses it; stop request and completed shutdown are distinguishable. |

Measure complete request latency, queue time, per-request allocations, bytes retained, throughput under mixed read/write load, p95/p99 delay of small requests behind large ones, and full deployment bytes. Test cold and warm paths separately. A scheduler microbenchmark can identify an overhead; only the end-to-end workload can show that moving the policy into Vive improves the database.
