# General type-checked resource protocols

A resource represents work that someone must finish. A file needs a close, a transaction needs a decision, and a task needs a join. **Custody** means holding that responsibility. Read the parameter modes and each return case together to see who holds custody after a call. [Custody on every path](spec/SPEC.md#vc-004) · [Library protocols](spec/SPEC.md#vc-011)

## Follow two owners through a lookup

After [building the compiler](README.md), run this from the repository root. The inputs are the key to insert, the value for the second map and the key to look up.

<!-- vive:run -->
```sh
example=surface/tests/modules/composition
./surface/vive run "$example/resident.vive" \
  --core-library "$example/resident-provider.vive" --entry get --inputs '[11,217,11]'
```

```json
{"value":222,"status":"ok"}
```

The program puts `5` and `217` under key `11` in separate maps. The lookup borrows each stored word from its own map. It copies the words into `Both(5,217)`, ends the loans and closes both maps. The scalar entry `get` adds the copied words. [Surface client](tests/modules/composition/resident.vive) · [Core lookup provider](tests/modules/composition/resident-provider.vive)

Try `--inputs '[11,7,11]'`. The helper `checked` returns `Err(0)` for the value `7`. The `?` inside `inspect` ends both loans as the error leaves the helper. The `?` in `run` then closes `other` followed by `map`. Both bindings use `using keep`, so the original error reaches `get`, which maps it to the scalar `0`. The command succeeds with `"value":0`. The [composition test](tests/component/test_composable_modules.py) also checks the full tagged result and rejects an edit of `other` while its word is borrowed.

## One compositional model

A close obligation belongs to a specific handle. Access can depend on storage shared with other handles. For example, duplicating a file descriptor creates two close obligations over a shared file offset. Keep six questions separate when reading a signature. [Value model](../docs/vive/20-vive-2-design.md#values-outcomes-and-responsibility)

| Fact | Question |
| --- | --- |
| Custody | Who must finish the operation, and what action discharges that duty? |
| Access | Which parents must stay live, and which reads or edits can coexist? |
| Validity | Which operation invalidates a view, index or generation? |
| Representation | Which backing, address, alignment or foreign layout does the operation require? |
| Mobility | Can the value move to another thread, be shared or survive suspension? |
| Outcomes and effects | Which values, owners and pending operations exist after each result, and which capabilities does the call require? |

## Resource-library contract

Declare the resource and its terminal operation in the library that owns the protocol. In the map client, `resource Map using close;` names the finalizer for modeled Surface traps. `put(edit map:Map, …)` allows an update and leaves custody with the caller. `find(view map:Map, …)` can lend a word for the success arm. `close(take map:Map)` consumes the map on both ordinary exits. A finalizer must consume the owner and return a result free of owned values on both exits. An operation that returns another owner is an explicit transfer. [Opaque owner rule](spec/SPEC.md#s-owner-001) · [Resident loan rules](spec/SPEC.md#s-loan-001) · [Core library guide](../core/std/resource.md)

For a fallible transition, give the caller a value that carries exactly the authority it can exercise. In the [buffered writer](tests/resources/buffered-writer/uncertainty/source.vive), `flush_outcome` takes a `Dirty` owner holding bytes `[17,33]`. Its `WriteState` result determines the next call.

| Result | What the caller knows | Next action |
| --- | --- | --- |
| `Cleaned(Clean)` | Both bytes were written. The application queue is empty. | Close the clean writer. |
| `DirtyLeft(Dirty,Code)` | The provider knows exactly which suffix remains. In the one-byte case it has written `17`. | Retry `33`. If retry refuses, the caller receives the dirty owner for explicit discard. |
| `NoReceipt(Uncertain,Code)` | The provider has stopped using the caller's storage. The caller lacks a receipt for the write. | Seek confirmation through `resolve` or release local tracking. Only a confirmed completion gives back a clean writer. |

Two cases return the same `Unknown(0)` after release. One leaves the file empty and one leaves `[17,33]`. Replaying the bytes would duplicate the write in the second case. The independent file observer records the sink bytes and each actual write request. These histories use synchronous, configured outcomes. [Expected histories](tests/resources/buffered-writer/uncertainty/CASES.json) · [Recorded qualification and limits](tests/resources/buffered-writer/uncertainty/README.md) · [Write progress research](../docs/research/write-progress-and-terminal-custody.md)

## Common checking rules

- A successful acquisition creates a duty before the next fallible operation. On each continuing path, account for every live owner. A return can finish the duty, transfer it to a callee or carry a pending owner back to the caller. Only the active sum arm and initialized fields carry duties. A partially built collection also needs to account for any staged element.
- `using keep h := acquire();` and `using replace h := acquire();` mark a binding for cleanup on an ordinary error return. Remaining marked owners finalize from the innermost outward. If a finalizer fails, `keep` preserves the current error and `replace` selects the finalizer's error. On success, finish or transfer each owner explicitly, even a local named `_`. In a payload pattern, `_` can discard only a copyable field. A consuming call removes the old duty before its result is inspected. [Marked bindings](spec/SPEC.md#s-owner-012)
- The acquisition error must match the enclosing Result’s error type. If it differs, use `match` and handle the acquisition’s `Err` arm explicitly. Only `replace` requires the finalizer’s error type to match too. With `import std.vector as v;` and result `Result[v.Count,v.Refused]`, write `using keep vec := v.init(cap);`. A later `count := v.len(vec)?;` releases `vec` on refusal. On success, write `done := v.release(vec);` before `return Ok(count);`. The finalizer’s refusal has type `v.Done`. Both policies check its declared domain. [Cleanup with a distinct error type](tests/component/test_failure_scope_loader.py)
- End a child's loan before editing, consuming or releasing its parent. Duties belong to individual bindings. An inner binding, such as a loop index, can reuse an owner’s name without changing the outer duty. At a branch join or loop back edge, the checker compares the duties that each continuing path leaves live. A fresh owner acquired inside a loop can be settled within that iteration. [Loans and backing](spec/SPEC.md#vc-005) · [Iteration examples](tests/resources/iteration-local-owners/README.md)
- Preserve the phase and identity of a transferred owner. A cancellation request can change the legal next operation even when the handle occupies the same word. The Core read library represents a pending request as `ReadJob<CancelRequested>` and requires a join to finish the worker. [Read cancellation and the earlier frame counterexample](../core/design/protocol-obligations/README.md)

## Resource coverage catalogue

RP-01 through RP-24 identify the families the design must accommodate. Each row states what the checker should track and what the driver must establish. For implementation status, follow the [named examples and evidence](#evidence-and-implementation-boundary). The [SSH lifecycle](../docs/vive/07-resources-and-ssh.md#ssh-lifecycle-contract) works through authentication, channel custody and shutdown in the proposed API, including rejected programs.

| ID / family | Obligations and common mistakes to catch | Driver or external boundary |
| --- | --- | --- |
| RP-01 — files and buffered writers | Close each handle; distinguish flush/sync from close; handle partial writes; prevent use after close and lost dirty-state errors | Filesystem durability and exact close-failure semantics are platform/driver contracts |
| RP-02 — sockets and duplex streams | Own both directions and the descriptor; distinguish EOF, half-close and full close; preserve short-transfer state | Peer response, delivery and connection termination require observations |
| RP-03 — SSH/TLS sessions and child channels | Enforce authentication state; close channels before parent sessions; prevent copied owners and escaping leases | Real authentication, crypto and remote closure need a concrete validated adapter |
| RP-04 — HTTP requests and response bodies | Finish, consume or abort a body under the client's policy; retain upload backing until done; return connections safely | Reuse, cancellation and protocol-version behavior belong to the client adapter |
| RP-05 — database connections and pool leases | Return a lease once; prevent use after return and outstanding work escaping into a reused connection | Server disconnect/recovery and pool health checks remain runtime concerns |
| RP-06 — transactions and savepoints | Commit, rollback or transfer pending responsibility; distinguish refused from unknown commit; discharge nested scopes correctly | Durability and exactly-once outcomes require authoritative storage/reconciliation assumptions |
| RP-07 — cursors, iterators and row views | Close the cursor; reject a row view after invalidating advance/reset; preserve transaction/snapshot dependencies | Real snapshot, isolation and storage guarantees need the engine contract |
| RP-08 — mutex/RW guards and critical sections | Release ownership; enforce read/edit exclusion, thread affinity and the guard's suspension policy | General deadlock freedom and scheduler fairness need separate arguments |
| RP-09 — semaphores, quotas and reservations | Return or consume each permit once; preserve accounting on refusal, timeout and cancellation | Admission policy, fairness and external quota authority are not automatic type results |
| RP-10 — scoped tasks and result observations | Scope owns child work; join/recover linear results; reject escaping borrows and premature parent cleanup | Blocking foreign work and panic/kill behavior require explicit support |
| RP-11 — channels and actor endpoints | Check payload/custody and protocol state; close valid ends; preserve pending messages and bounded backpressure | Network delivery/supervision and general distributed liveness are separate capabilities |
| RP-12 — subprocesses and pipes | Account for process handles and pipe ends; wait/reap or transfer a supervised child; order cancel/terminate/join | Signals, descendants and uninterruptible OS work need adapter policy |
| RP-13 — callbacks, subscriptions, watchers and timers | Unregister and establish the declared callback-drain condition before releasing captured data | Queued/reentrant callbacks need accurate runtime dispatch and quiescence semantics |
| RP-14 — GPU buffers, streams and events | Keep buffers/parents live through device work; respect stream/event ordering; reject early reuse or free | Device completion, context loss and SDK behavior need target-specific validation |
| RP-15 — completion I/O, DMA and pinned buffers | Track target completion, cancellation acknowledgement, operation tag and write grant separately; reject overlapping writes | Accurate backing identity, stable addresses and correctly attributed completions are assumptions |
| RP-16 — memory mappings and shared backing | Unmap only after loans end; distinguish mapping identity from shared physical backing; preserve device/file dependencies | Foreign aliases and concurrent external mutation cannot be inferred away |
| RP-17 — arenas, pools, keys and witnesses | Reject stale generations, invalidated indices and reset with live loans; handle finite-generation exhaustion | No promise of endless finite-key reuse plus permanent stale-key rejection |
| RP-18 — temporary files/directories and staged output | Delete, publish or transfer ownership on the right outcomes; retain partially completed output policy | Crash cleanup, atomic publication and persistence require filesystem/runtime support |
| RP-19 — resource-bearing records, sums and containers | Preserve field duties, selected-arm ownership and initialized prefixes; failed growth returns custody | User-defined terminal policies and concurrent mixing need explicit admitted support |
| RP-20 — foreign handles, plugins and exported loans | Pair with the correct allocator/releaser; validate representations; reject callback/borrow escape and invalid thread/unwind use | FFI wrappers and foreign implementations remain part of the trust boundary |
| RP-21 — remote leases and distributed lock tokens | Keep lease identity/epoch, renewal and release duties; reject stale local authority where modeled; expose uncertainty | Clock/expiry, fencing and authority behavior need an external protocol contract |
| RP-22 — secret-bearing contexts and key handles | Restrict copying/export and allowed use states; apply the declared disposal/zeroization policy | Erasure across copies, hardware, OS and side channels requires separate evidence |
| RP-23 — async streams, generators and pipelines | Finish or cancel/drain the producer; retain yielded-view dependencies; return outstanding buffers/results | Non-cooperating producers and external transport require explicit termination policy |
| RP-24 — thread-affine UI/media/device contexts | Dispose on an admitted thread/context after dependents; reject invalid transfer or suspension | Framework callbacks, device shutdown and platform lifetime rules need adapters |

## Required acceptance grid

When extending a family, record the acquisition point, each transition and the owner on every exit. Specify which finalizer failures consume the handle, which return it and which leave a pending obligation. State the backing, parent dependencies, mobility and any host grant. Reuse a checked Core library when it already expresses these facts. A new primitive needs the corresponding Core model and its preservation, interference and partition laws. [Library protocol requirements](spec/SPEC.md#vc-011)

| Path to exercise | What to observe |
| --- | --- |
| Acquisition succeeds or fails partway | Check the exact owners that exist. A second acquisition failure must leave a way to settle the first. |
| Normal return, early return, error or modeled trap | Record the cleanup order, count and caller-visible result. Try a use after consumption and an exit that abandons a duty. |
| Transition, growth or finalization refuses | Check the returned phase, instance and retry rights. Include zero-valued errors and both primary and cleanup failures. |
| A child, callback or task holds access | Try editing or releasing the parent with the dependency still live. After join, account for every transferred owner and each result. |
| Cancellation before or after submission, uncertain completion or service shutdown | Observe the request, acknowledgement, target completion and point where backing becomes reusable. Record the owner of any unresolved work. |

Give a reason for inapplicable paths. Pair accepted programs with rejected neighbors and stable diagnostics. For a driver, fix the expected events independently, inject the named failures and observe the external effects. Link the source, provider, tool revision and receipt from the qualification. Edit the catalogue here when a family changes. The [paired spec generator](../scripts/specs.py) copies the table into the [resource appendix](spec/SPEC.md#resource-coverage-appendix). Follow the [spec workflow](../docs/spec/README.md) and [test guide](TESTING.md).

## Typed concurrency and progress

A joined `parallel` call has a continuation for each pair of worker outcomes and one for launch refusal. Refusal to start preserves both input frames. After launch, the parent must account for both results, including a sibling that finished before observing a cancellation request. A service that retains an owner across requests also needs a shutdown or recovery path. [Joined work](spec/SPEC.md#vc-008) · [Cooperative cancellation](spec/SPEC.md#vc-009) · [Core task library](../core/std/sync.md)

The optional `[deadlock_free]` promise covers the checked lock, join and channel interactions of a framed procedure. The network progress theorem has its own assumptions, including finite straight-line programs and reliable capacity-one channels with one sender and one receiver. Termination of blocked foreign work depends on the driver. Parallel checking of compiler bodies and runtime scheduling have separate tests. [Protocol safety and progress](spec/SPEC.md#vc-010) · [Network proof](../core/Vive/Deadlock.lean)

## Evidence and implementation boundary

| Question | Where to look |
| --- | --- |
| Which collections can I use from Surface? | The [Surface library](std/README.md) lists the imports, provider and operations. The [vector](std/vector.vive) shows `view`, `edit` and `take` on the same owner. |
| What happens when a write refuses? | The [buffered writer](tests/resources/buffered-writer/README.md) covers refusal before a write, [known prefix progress](tests/resources/buffered-writer/prefix/README.md) and [uncertain progress](tests/resources/buffered-writer/uncertainty/README.md) in separate sets of cases. Filesystem durability requires a separate observation. |
| Who owns a submitted transaction? | The [commit-ticket control](tests/resources/commit-ticket/README.md) checks abort before submission and release after submission. Its provider models the external commit. For a concrete storage application, see the [durable key-value server](../examples/durable-kv/README.md). |
| What does the SSH example exercise? | The [proposed SSH contract](../docs/vive/07-resources-and-ssh.md#ssh-lifecycle-contract) specifies parent/channel order. The [fixture](../experiments/ssh_faults.py) injects failures into a simulated session. Authentication, cryptography and remote closure require a real adapter. |
| When can an asynchronous operation release its buffer? | The [Core read worker](../core/examples/resource/pending-read.vive) holds its socket while a read can still complete. Joining waits for the worker to finish. The [async operation study](../docs/research/async-operation-contracts.md) examines independent receipt and backing lifetimes for completion I/O. |

## Primary design checks

- [Core systems examples](../core/design/expressiveness.md) trace captures, partial construction, stale keys, descriptor aliases and completion I/O. The [feature ledger](FEATURES.md) connects these mechanisms to their design requirements.
- Rust permits safe code to suppress a destructor. A protocol that requires finalization must track that obligation explicitly. [Rust `mem::forget`](https://doc.rust-lang.org/std/mem/fn.forget.html)
- Linux can report a close error after releasing the descriptor. Check the driver's exact consumption and durability semantics before offering retry. [Linux `close(2)`](https://man7.org/linux/man-pages/man2/close.2.html)
- The proposed Erlang comparison needs a pinned OTP release and analysis configuration. Record rejections, warnings, runtime failures and unsupported cases separately for payload errors, custody transfer, shared edits, captures and wait cycles. [Erlang types](https://www.erlang.org/doc/system/typespec.html) · [Dialyzer](https://www.erlang.org/doc/apps/dialyzer/dialyzer.html)
