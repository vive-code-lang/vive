# Scoped tasks, shared owners and cancellation

Use a joined scope when the parent needs results or resources back from its workers. The parent can continue once every launched worker has returned, including when one worker fails. Cancellation is cooperative. A worker can finish before it observes a request, and its earlier writes persist. Choose the scope by what the caller needs to recover.

| My workers need to… | Use | What the parent gets |
| --- | --- | --- |
| Run two ordinary calls | [`parallel`](#join-two-calls) | A continuation for the two outcomes, or both inputs if launch fails |
| Request cancellation when either job fails | [`task_pair`](#return-both-typed-results) | Two independently typed results after join, or both unstarted jobs |
| Process a buffer with a chosen worker count | [`task_group`](#schedule-independent-jobs) | Results at the original indices and a prefix of unstarted jobs |
| Take turns editing the same payload | [`shared_with` or a guard](#share-one-owner) | The updated payload when the root closes |

## Join two calls

Add `!{spawn}` after the exits of each public caller of `parallel`, `task_pair` or `task_group`. A private helper infers the requirement and passes it on to its callers. [Spawn authority](../../surface/spec/SPEC.md#s-effect-001)

The `outcomes` example starts with jobs 29 and 10. Each call to `arm` consumes its job and produces `Accepted` when its rejection flag is zero, or `Rejected` otherwise. From `core/`, after [setting up Core](../README.md#try-it), inspect the case where only the right worker rejects.

```sh
lake exe nativeC reference std/tests/sync/results.vive outcomes 0 1
```

The JSON reports `status` as `ok` and `result` as `19`. The expression `match parallel arm(move a, left) | arm(move b, right)` selects `ok(w), err(f)`. The caller unpacks the accepted job and the rejected job and returns their difference (29 − 10). With both flags zero, `ok(w), ok(v)` returns their sum (39). The other started outcomes are `err(e), ok(v)` and `err(e), err(f)`. Only `unstarted` returns both original jobs. [Source](tests/sync/results.vive) · [Native expectations and launch refusal](tests/sync/main.c)

Reference evaluates the joined control flow sequentially. Native starts the right call on a pthread, runs the left call on the current thread, then joins. Both workers finish before the selected arm runs. Workers may recurse.

For physical destinations, use `invoke parallel left(frame) | right(frame) ?` or `if try invoke parallel left(frame) | right(frame)`. Core checks that the grouped refusal paths meet the same custody requirements. [Continuation order](../../surface/spec/SPEC.md#join-two-procedures)

### Choose which places each worker can access

- Each use of a logical scalar gets its own snapshot. Both workers can read the same record through shared references when every reachable field permits sharing. The same rule covers slices, variants and typed stores. Private records and resources opt in with `derive share`, which also checks their fields. Opaque host storage, scoped positions and untyped owners cannot be shared. [Shared point example](tests/sync/results.vive)
- Editing or consuming an owner requires a distinct slot. Transferring a private record or resource requires `mobile`, checked recursively on its fields. Public structural records inherit mobility. A worker must be free of reachable faults and call only providers with a concurrent-call contract. [Worker admission](../spec/SPEC.md#vc-008)
- In [`word_pair` and `weighted_pair`](tests/sync/results.vive), the readers index one shared `span` or a pair of `bytes<u16be>` weights and `view<word>` counts. The workers receive each descriptor in its declared layout. `four_words` lends two ranges to `word_pair`, which shares each range with two nested readers. You can also lend a range such as `xs[first..]` until the join.
- Two closures can capture the same scalar for reading. Editing or taking the same place in both closures is rejected. If a closure takes a mandatory job, launch refusal leaves the closure available for a synchronous retry. [Lexical workers](tests/sync/closures.vive)
- In [`split_marks`](tests/sync/results.vive), two workers edit `bytes[..cut]` and `bytes[cut..]`. The parent lends both ranges before launch. In a [scope with three children](../../surface/tests/concurrency/scopes/partition.vive), use two cuts. On `mutbytes<u16be>`, cuts 1 and 2 let each child paint one cell of a six-byte input. An invalid cut refuses the call, a refused launch selects `unstarted`, and an empty range makes its worker refuse the first write. The sibling still runs. The explicit `paint_jobs` example also gives the first worker a private copy and the second a computed owner. Launch refusal leaves the earlier edit visible and releases both temporaries. [Proof coverage](../design/checked-declarations.md#check-proof-coverage) proves `workerSeparation` for both joins and for `distribute`, where both workers copy from the same read-only input. It also covers [workers that receive disjoint ranges as inputs](../bench/concurrency/joined-bytes/fill.vive).
- Distinct byte windows can still share the descriptor’s auxiliary stack of saved words. Both workers and their selected callees must leave that stack untouched, including during bulk cleanup. They may use their own private stacks. An open generic call records a `sharedBank` requirement for each shared argument and checks the selected implementation at instantiation. A separately compiled worker reports the argument positions whose stacks it may change. [Capture and stack checks](tests/sync/ownership.py)

## Return both typed results

Import `std.tasks (Task, TaskResult, task_pair)` and implement `Task` for a nominal job type. Its associated types describe what `run` returns on success and refusal. In the example below, `primary` takes the request, edits a cancellation token and returns the request on either exit. [Task library](tasks.vive) · [Complete client](tests/sync/tasks.vive)

```vive
impl Task<Request,Request> for Request
  run = primary
```

Import `std.sync (Cancellation, cancel_new, cancel_release)`. Create a token with `invoke cancel_new(token)?`, then test `if try invoke task_pair(token, left, right, first, second)`. Each job can have its own value and error types, including payloads that own resources. Declare each result place as `TaskResult<Value,Error>`. A closure with mobile captures and type `Task<Value,Error>` can supply either job. Core infers a worker-safety requirement for the callback and checks the selected implementation at specialization.

Inside [`task_attempt`](tasks.vive), `match try Task.run<J,A,E>(move job, edit token)` binds either `ok(value)` or `err(error)`. Supply all three types because the input job `J` alone does not determine the two output types in a generic caller. Each branch moves its payload into the corresponding `TaskResult` case.

A launch refusal preserves both jobs. After a successful launch, each result is `Finished(value)` or `Failed(error)`. A failing worker requests cancellation before publishing its result. Its sibling can check the token and take its own error path, or complete successfully. Match both results. The caller retains the token for nested scopes and releases it when finished.

A pending request does not prevent `task_pair` from launching. In [`precancelled(0, 1)`](tests/sync/tasks.vive), the caller sets the token before dispatch. On launch, job 7 ignores the token and returns `Finished(Request(7))`. Job 13 checks once at entry and returns `Failed(Request(13))`. The caller unpacks both payloads, checks that the request is still set and releases the token. If launch fails, it unpacks the original jobs instead. The [native checks](tests/sync/main.c) exercise both choices for each job. By contrast, a [group](#schedule-independent-jobs) that sees a pending request claims no jobs.

A Surface `scope` can launch several children before a later launch is denied. It joins the started children and preserves their writes. The [scope checks](../../surface/tests/component/test_scoped_tasks.py) exercise partial launch separately from refusal of a pair.

The `renderedTaskPair` proof checks the two tagged results in the `pair` client and the C unions that carry them. For input zero, the primary returns `Failed(Request(0))` and signals cancellation. The sibling can observe the clear flag any finite number of times. Its first set observation leads to `Failed(41)` and another signal. The joined caller returns 43. For any nonzero input `n`, both jobs finish successfully and the caller returns `n + 19` modulo 2⁶⁴. Launch refusal returns `n`, and allocation refusal preserves the previous public output. The hosted and emitted callers have identical sets of returned values, chronological atomic calls and replies, and final allocation tables. [Source and C equivalence](../../proofs/lean/ViveProofs/Protocols/Sync/TaskPair.lean) · [Typed job results](../Vive/C/Sync/TaskPair/Typed/Jobs.lean) · [Emitted job results](../Vive/C/Sync/TaskPair/Generated/Jobs.lean)

After launch on input zero, the source finishes exactly when the primary receives its 13 required turns, selected by even priorities. Every subsequent priority stream finishes after the first signal. In the C model a primitive selection performs one atomic operation and its surrounding private instructions. Completion requires a left selection followed by two right selections, with other selections allowed in between. Both models finish under fair schedules. They share the same fresh allocation or refusal and assume the parsed provider’s atomic order, valid caller storage and ordinary pthread execution with successful cancellation masking, restoration and join. [Source progress criterion](../Vive/C/Sync/TaskPair/Typed/Outcome.lean) · [C schedule criterion](../Vive/C/Sync/TaskPair/Generated/Result.lean)

## Schedule independent jobs

Use `task_group` for a runtime-sized batch when each job can complete using only its own inputs. Implement `IndependentTask` and pass the scheduler a cancellation token, a buffer of jobs and a positive worker count. In the nine-request example, each request is a mobile resource returned on either outcome. The caller reads results over `jobs.len..9` and recovers the requests still in the buffer. [Batch client](tests/sync/tasks.vive) · [Scheduler](tasks.vive)

| Outcome | What to process |
| --- | --- |
| Construction refused, including zero workers | The caller retains the token and all original jobs. The result place is vacant. |
| Joined with `k` of the original `n` jobs still in the buffer | Retry or settle `jobs[0..k)`. Take one `Finished` or `Failed` result at each original index in `[k,n)`. The caller retains the token. |
| Token already cancelled, construction succeeds | All jobs remain in the buffer and all result slots are vacant. |

Workers claim from the end of the buffer. Under the job lock a worker checks the token, reserves the output at the original index, and takes the job. It releases the lock before running the callback and fills its reserved slot directly. A failed job requests cancellation. A claim racing with the request may still run, so use the returned buffer length to locate the results. Retry an unstarted prefix with a fresh token.

The scheduler uses at most one worker per job and splits the worker count in two recursively. Launch depth is logarithmic. If a subgroup cannot launch, the current thread runs its lane. A lane can claim multiple jobs. The native checks exercise initial and nested launch refusal, pre-cancellation and a cancellation race. [Native checks](tests/sync/main.c)

### Reserve a result slot

Use `destinations<T>` when workers know where each result belongs. Allocate with `slots.prepare pool capacity ?`, then borrow `out := &pool`. A claim at a vacant index returns a single-use `destination<T>@out` tied to that exact view, including across calls. An invalid, reserved or filled index refuses the claim. Use the ticket to fill one slot or cancel its reservation. Both operations consume the ticket and always succeed.

```vive
fn write<T>(out:&destinations<T>, index:word, take item:T) ! item
  slots.claim ticket out index ?
  slots.fill out ticket item
```

In `slots.fill(out, ticket, make())`, the view supplies the result type.
If `make` fails, the ticket is still live. The handler can fill the slot
or cancel the reservation.

In a logical function, `slots.claim` infers a fresh ticket’s type from the view in scope. Likewise, `slots.finish` infers `slots<T>` for fresh result storage.

Separate workers can hold distinct views of one arena if the payload is mobile. Claim sets one atomic membership byte. Fill writes the payload, and cancel clears the byte. Workers have no access to resident reads or a shared count. After join and the last loan, `slots.finish results pool` consumes the arena, counts the filled cells by their membership bytes and returns ordinary `slots<T>` over the original allocation. [Worked collisions and cancellation](tests/sync/destinations.vive) · [Membership model](../Vive/Core/Destination/History.lean) · [Task-group benchmark](../bench/concurrency/destinations/README.md)

Inspect `destinationOwnership` in the [coverage report](../design/checked-declarations.md#check-proof-coverage). For one active arena the Reference proof tracks each reserved index and its one live ticket across worker steps. A deposited payload stays at that index until recovery. Both ordinary exits close the arena. The worker proof can also check a worker supplied with a view and ticket, assuming calls without either preserve the arena. Termination and native synchronization are outside these proofs. [Reference proof](../Vive/Core/Reference/FrameOccupancy/Arena/Persistence.lean) · [Worker proof](../Vive/Core/Destination/Steps.lean)

## Share one owner

Import `sync.vive` to share a mobile payload, including one that requires settlement. Keep the root for recovery. Give each worker a separate handle and release those handles before closing the root. [Shared-owner library](sync.vive) · [Shared map](tests/sync/store.vive)

| Operation | Ownership and refusal |
| --- | --- |
| `shared_new(value, root, share)` | Move `T` into a mutex-protected cell. Receive `SharedRoot<T>` and `Shared<T>`. Allocation refusal retains `value`. |
| `shared_clone(share, other)` or `shared_acquire(root, other)` | Create an additional handle. |
| `shared_lock(share, held, value)` | Wait for access, then exchange the handle for a `SharedGuard<T>` and the payload. |
| `shared_try_lock(share, held, value)` | Attempt the exchange without waiting. Refusal retains `share`. |
| `shared_unlock(held, value, share)` | Publish the payload, consume the guard and restore the handle. |
| `shared_release(share)` | Consume one handle. |
| `shared_close(root, value)` | Recover the payload and destroy the cell. If a handle or guard is live, retain `root` and refuse. |

For automatic unlock, implement `SharedEdit` for a context, set `Value = T`, and bind `apply` to a procedure that edits both context and payload. Call `shared_with(edit share, edit context)`. The callback must satisfy [isolation](#what-isolation-buys). Both ordinary exits preserve edits, unlock and propagate the callback’s outcome. In `after_error(11)`, the callback adds 11 to a cell starting at 11 and then refuses. The caller successfully locks the cell again, adds its error-path bias of 10, and recovers 32. [Client](tests/sync/lock.vive) · [Native expectation](tests/sync/main.c)

The `renderedSharedCells` proof connects each selected typed helper to its emitted worker. The two execute the same buffer and provider operations. Every returned source execution and every completed C replay give these observations under the corresponding hooks. The C replay requires exactly one unit of its interaction budget per buffer or shared-cell action. The typed output slots agree with the live values read from the C frame, and the typed handle table is exactly the projection of the C table and its backing allocations. Each live cell continues to own a distinct backing pointer. It tracks an entire C object through the one-element buffer, including its declared type, size, put/take casts, guarded caller fields and the adapter’s staged results. Creation failure restores the original element. An acquired guard owns the empty carrier, and unlock installs the edited element. Clone and release adjust the reference count, and successful close returns the last element and retires both allocations. These method-level statements cover the word in `after_error`, the nested buffer in `grouped` and `group`, and the compound store in `run`. The typed allocation policy agrees with the physical hook, or is constructed from that hook. A returned guard carries its original backing pointer. The theorem derives its execution scenario from the caller’s actual arguments, the current ownership and count, fresh allocations or refusals, mutex outcomes and a coherent close observation. Blocking acquisition admits any finite number of earlier errors. The payload is opaque to the helper, and the C model assumes ordinary assignment of the indicated object type, valid disjoint storage, the modeled 64-bit layouts and the selected allocator and mutex outcomes. [Issued transfer methods](../../proofs/lean/ViveProofs/Protocols/Sync/Transfers.lean) · [Invocation theorem](../Vive/C/Sync/Carried/Response.lean) · [Typed correspondence](../Vive/C/Sync/Carried/Comparison.lean) · [Runtime scenarios](../Vive/C/Sync/Carried/Scenario.lean) · [Physical postconditions](../Vive/C/Sync/Carried/Storage.lean)

The `renderedMutexEdit` proof for `after_error` follows the one-element word buffer through creation, the guarded callback, a second optional edit and root recovery. If the callback refuses, its first addition still takes effect. With a successful second acquisition, the result is `11 + n` for `n < 10` and `21 + n` otherwise, modulo 2⁶⁴. A declined try-lock leaves the first sum intact. Buffer allocation, cell allocation or mutex initialization failure leaves the caller’s result untouched. For each such path the hosted source scheduler and issued C caller complete with the same result and a common trace of payload and descriptor operations. Every returned source execution agrees with every returned C invocation under the aligned choices. The C model counts one operation for allocation failure, five for cell refusal, and either fifteen or twelve for a completed edit with or without the second lock. Each earlier failed lock or stale close adds one. This count is the exact minimum replay budget. The source history captures each provider reply. The final source reservation balance and both physical allocation tables equal their initial values. The theorem admits any finite number of lock errors and positive close observations before the successful calls. For a supplied C retry trace it constructs the corresponding source provider and reservation policy. The ordinary case uses matching allocation and try-lock hooks directly. It checks the source instruction paths, issued adapters, inline transfers, header helpers and shared provider, with assumptions of fresh disjoint storage, the indicated lock and allocation outcomes, successful mask/restore and ordinary synchronous C and pthread behavior. [Issued caller](../../proofs/lean/ViveProofs/Protocols/Sync/Locks.lean) · [Source and C correspondence](../Vive/C/Sync/Lock/Typed/Observed.lean) · [Buffer lifecycle](../Vive/C/Sync/Lock/Lifetime.lean) · [Retry proof](../Vive/C/Sync/Lock/Plan.lean)

For protected I/O, use an explicit guard and settle it on both exits. The guard stays on the thread that locked the mutex and counts as a handle until unlock. Lock and unlock allocate nothing. Explicit guards are non-reentrant. The caller is responsible for lock order. Scheduling fairness depends on the provider.

The Lean checker parses the six shared-cell operations in `runtime/sync.c`. It follows both allocation failures, the atomic share count, mutex acquisition, the descriptor copy on each side of the critical section, and the final destroy and free. The locked cell retains physical descriptor bits while its logical payload belongs to the guard. From these operations Lean derives the typed transfer bank and the task-group provider contract. Every completed `grouped` or checksum `group` schedule through this interpreter has the specified result and restores both physical tables from an initially unlocked store. [Provider transitions](../Vive/C/Sync/Shared/Transition.lean) · [Contract derivation](../Vive/C/Sync/Runtime/Service.lean) · [Client proofs](../../proofs/lean/ViveProofs/Protocols/Sync/Pthreads.lean)

The acquire load at close can observe an earlier count. An increment from zero needs the unique root and happens before its next close. Write-read coherence places that increment in the prefix observed by the load. Reading zero therefore reaches the current count, and the acquire synchronizes with every preceding release through the chain of atomic read-modify-write operations. A positive observation can refuse close. The proof assumes the C11 ordering rules, valid allocation identities and share counts, and an initialized pthread mutex unlocked by its holder. The hosted interpreter models waiting, try-lock refusal and lock errors. [Count history](../Vive/C/Sync/Shared/Ordering/Read.lean) · [C11 release sequences, §5.1.2.4](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf) · [Coherence, DR 402](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2243.htm#dr_402) · [POSIX mutexes](https://pubs.opengroup.org/onlinepubs/9799919799/functions/pthread_mutex_lock.html)

## Atomics and cancellation

`atomic_new(initial, atom)` creates an `AtomicWord`. Use `atomic_clone` for each extra handle and `atomic_release` to retire it. The last release destroys the allocation. `atomic_load` reads the word and `atomic_store` replaces it. `atomic_exchange` and `atomic_fetch_add/sub/and/or/xor` return the previous word. Arithmetic wraps modulo 2⁶⁴. `atomic_compare_exchange(atom, expected, desired, old)` updates the value exactly when `old == expected`.

Create a `Cancellation` with `cancel_new` and distribute handles with `cancel_clone`. A call to `cancel_request` on any handle sets the token permanently. `cancel_requested` reads the flag. `cancel_check` refuses when set. A worker can register `on fail` cleanup and call `cancel_check(edit token)` inside its loop. Release each handle with `cancel_release`. Blocking calls run until they return. Join establishes that the worker and its cleanup have finished. Host pthread cancellation stays deferred through protected native entry and join. [Cancellation with cleanup](tests/sync/stop.vive)

In `cancel_join`, the worker moves the count from zero to one. The other worker waits for a successful compare-exchange from one to seven before signalling cancellation. The first worker’s failure cleanup adds one and releases its local clone. For every completed hosted launch through the parsed provider, the parent reads eight after joining. Launch refusal returns zero, and either allocation failure returns refusal. All paths retire their handles. The proof checks the two source loops, derives the exact ordering of their seven effective operations and accounts for each retry in the host journal. [Source client theorem](../../proofs/lean/ViveProofs/Protocols/Sync/Joined.lean) · [Handshake order](../Vive/C/Sync/Joined/Handshake.lean)

`renderedHandshake` checks the conditional fork, thread trampoline, captured cells, worker labels, adapters and continuation in the emitted C. The public theorem also checks the wrapper through result publication and restoration of the caller’s cancellation state. The source and C models have equal sets of returned observations, including every primitive call and reply in order, status, word and final allocation table. For each C journal the proof constructs an instruction schedule that produces it on the actual hosted Vive scheduler. Each allocation may fail or return a fresh non-null handle. The runtime proof checks later calls against the live handles and their exact reference counts. [Issued export](../../proofs/lean/ViveProofs/Protocols/Sync/IssuedJoin.lean) · [Observation equivalence](../Vive/C/Sync/Source/Comparison.lean)

An arbitrary policy can decline the conditional launch. If it succeeds, a fair source schedule finishes whenever even and odd priorities both occur arbitrarily late, including ordinary round-robin execution. The proof counts the finite instructions before each required atomic interaction and the two return paths after cleanup. At atomic interaction boundaries the C model finishes exactly when the selected actors include right, right, left, left, right, right, right in order, with arbitrary intervening selections. The model uses linearized primitive calls, separate caller cells, 64-bit sizes and successful pthread masking, restoration and join. The C compiler, target, pthread implementation and scheduling fairness are external assumptions. [Source termination](../Vive/C/Sync/Source/Termination.lean) · [Private instructions](../Vive/Core/Reference/Interleaving/Segments/Reader.lean) · [C selectors](../Vive/C/Sync/Joined/Schedule.lean)

The Lean checker reads the active definitions in `runtime/sync.c`, including the macro that emits the six updates. It checks the field, operand, memory order and result assignment of each primitive. The selected Vive wrappers and their emitted private C workers both execute with that provider. The `renderedAtomics` report checks each method, its nominal layouts, the adapter’s staged copies and the branches that consume the reply. Reference counts match the logical inventory, the last release frees the allocation, and strong compare-exchange publishes the old word on either comparison outcome. Within one allocation lifetime, every check ordered after a cancellation request refuses. [Installed wrappers](../../proofs/lean/ViveProofs/Protocols/Sync.lean) · [Emitted method proof](../../proofs/lean/ViveProofs/Protocols/Sync/Workers.lean) · [C operations](../Vive/C/Sync/Atomic/Events.lean) · [Cancellation histories](../Vive/C/Sync/Cancel/History.lean)

These guarantees use a linearized history of C primitives. The target supplies the standard atomic operations, a 64-bit `size_t` and a round trip through `uintptr_t` and `uint64_t` for live allocation addresses. Allocation may fail or supply a fresh address. Each operation needs a live handle, and a clone needs a representable count. Preprocessing, the C toolchain and the platform implementation of atomics are trusted. [C11 atomic operations, §7.17](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf) · [Projection check](tests/sync/Projection.lean)

## Resource-scoped calls

The key-value server syncs its journal while holding the store lock. Its `permit[write@store.file,sync@store.file]` call restricts `log.execute` to two effects on the journal. The server unlocks on both exits and replies to the client after unlocking. An attempt to write to the socket inside the restricted call would fail admission. [Server call and both unlock paths](../../examples/durable-kv/service/server.vive)

Each permission names an input or a field and covers that path’s descendants. A private field name identifies the resource without exposing its value. A field passed on its own keeps its source name. For example, `permit[sync@ctx.fd] invoke sync(ctx.fd)?` permits syncing the captured handle. In Core write `call.permit[write@0.file,sync@0.file]` for argument zero. Projections, moves, repacking, selected methods, callbacks and both outcomes carry resource identities. A merge retains identities common to all paths.

A trusted C declaration can add `effect sync@fd` after the symbol and optional callback. `effect pure` promises a provider free of effects. `nowait atomic.load@id` declares a nonblocking effect. A callback contributes its own effects on every invocation, including retries. The target must also be worker-safe. An unclassified provider fails restricted-call admission.

### Check for deadlock

To make progress part of a checked contract, declare `fn run [deadlock_free](...)` or `proc run deadlock_free in ...` on an entry or method. Each selected implementation inherits the promise. The checker explores a finite model of waits across both exits, cancellation and launch refusal. Ordinary procedures skip this exploration. To inspect one concrete entry, even without a promise, run from the repository root. [Two channel orders](../bench/concurrency/network-effects/README.md)

```sh
./dev coverage core/std/tests/sync/results.vive outcomes --waits
```

For a promised entry, `projectedProgress` describes the admission model and `progress` reports the independent verifier’s result. The verifier follows checked instructions and actual provider arguments through both exits, transfers, callbacks, forks and joins. When the checked graph has no native provider, the verifier follows each possible exit without tracking slot identities. It can report unsupported opaque waits or recursive calls. [Instruction verifier](../Vive/Core/Effects/Control.lean) · [Coverage fields](../design/checked-declarations.md#check-proof-coverage)

When no worker can advance in the interaction model, `--waits` reports a [local cycle](../design/protocol-obligations/fifo-progress/busy.vive) if a worker’s local steps have no path to an interaction, fork or return. A local loop with a path to a return can still pass.

The model covers lock creation, acquisition and release, and opening, sending, receiving, selecting and closing one-slot channels. Unknown waits, possibly aliased lock orders, blocking channel operations under a held mutex and recursion with unknown interactions prevent certification. External locks share an ordering class. Repeated creation at an unresolved site cannot establish distinct identities.

The execution proof rules out a state in which every worker is blocked on a declared wait or pending join. Lock dependencies increase in rank. Consecutive interaction steps with a blocked channel decrease a second rank. Local computation can still loop. The model assumes valid handles and layouts, distinct resources where identities differ, private creations, no lock held at entry and providers obeying their wait and return rules. An external participant can hold a lock indefinitely. Termination, starvation, fairness and OS waits are outside the proof. [Execution proof](../Vive/Core/Effects/Execution.lean) · [Ranks](../Vive/Core/Effects/Traces.lean)

## What isolation buys

A worker-safe provider can run concurrently and may wait. Use `isolated invoke f(inputs, outputs)?` for a callback that can finish using its own inputs. Isolation excludes reachable faults, protocol interactions, unmodeled foreign effects and native storage providers. The callback may edit its arguments, allocate ordinary Vive storage, perform other isolated computations and return a typed failure. Slot and loan rules still apply.

An independent job receives no scheduler token and cannot poll a sibling, acquire a mutex or wait for a channel. The callback of `shared_with` cannot acquire a second lock while holding the first one. A total Core `fork` can fall back to serial execution on launch refusal only when both selected workers are independent. A fallible `parallel` retains its unstarted continuation.

The solver propagates unresolved requirements through generic calls. Packages carry inferred permissions for opaque workers. Replacing a worker can invalidate isolation even if its C signature and thread-safety declaration match. For a resolved graph, Lean proves that a permitted worker satisfies the local policy and that every checked call site retains the permission. The theorem assumes compiler reachability and local effect rules, including imported promises. Native runtime correctness and termination are outside its scope. The coverage report lists `workerSafety` and `isolation` separately. [Effect solver](../Vive/Core/CallEffects.lean) · [Check coverage](../design/checked-declarations.md#check-proof-coverage)

## Memory ordering and trust

Writes before launch happen before the child starts. Each worker’s writes happen before the parent continues after join. Unlock synchronizes with the next successful lock on the same cell. A successful root close observes all handle releases. Public atomics and cancellation use sequential consistency across cells. Other ordering between independent workers must come from a provider contract. Concurrent unsynchronized access to the same mutable Vive storage is forbidden.

In a package, select `sync` or `tasks` in the standard modules and grant `std@1/sync.vive` in `[native].trust`. For raw native exports, grant `--trust-foreign-module std/sync.vive`, compile `runtime/sync.c` and link with `-pthread` using paths relative to `core/`. The provider manages reference counts and transfers complete buffer descriptors. Vive owns and edits the elements. The foreign provider requires native execution. [Package manifest](../../examples/durable-kv/service/vive.toml) · [C provider](../runtime/sync.c)

From the repository root, run `./dev check calls --test core/std/tests/sync/check.py`. The [ownership](tests/sync/ownership.py) and [effect policy](tests/sync/policies.py) checks need only `vive`. The [pthread client](tests/sync/workers.py) embeds the checked workers with `nativeC export-local` and compiles the [C host](tests/sync/main.c) twice to exercise real launches and injected failures. Run that client alone with `./dev check calls --match sync/workers.py`. With both tools already built, `python3 std/tests/sync/check.py` from `core/` replays all three.

## Design sources

- Disjoint mutable places, shared reads and checked window splits express which resources each branch may change. [Concurrent separation logic](https://www.sciencedirect.com/science/article/pii/S0304397506009248)
- Joined scopes bound the lifetime of a child’s borrow. Surface also requires each observation to be consumed exactly once. [Scoped threads](https://doc.rust-lang.org/stable/std/thread/fn.scope.html)
- Strict scheduling separates nested lifetimes from worker counts. Vive’s task group uses a shared job queue, so work-stealing bounds are outside its contract. [Scheduling fully strict computations](https://doi.org/10.1145/324133.324234)
- Safe memory access and deadlock prevention require distinct arguments. Vive excludes nested synchronization inside `shared_with`, while arbitrary guard protocols can deadlock. [Ownership types and lock discipline](https://doi.org/10.1145/582419.582440)
- Session types account for peer failure. Vive supplies typed two-party sessions and explicit cancellation outcomes. General multiparty progress and cancellation termination are outside that contract. [Two-party sessions](duplex_session.vive) · [Affine multiparty session types](https://mrg.cs.ox.ac.uk/publications/affine-rust-programming-with-multiparty-session-types/main.pdf)
