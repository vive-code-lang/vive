# Scoped tasks, shared owners and cancellation

In a Surface `fn`, use `parallel` with two ordinary worker calls. Each call lists its input and result places in frame order. The worker signatures determine the types of new result places. The right call runs on a new pthread and the left runs on the current thread. A successful launch always joins both calls before the parent continues.

```vive
parallel arm(a, left, w, e) | arm(b, right, v, f) -> both, first, second, neither, refused
```

Suppose `arm(take job:Job, reject:word) -> ok:Accepted ! error:Rejected`. Each label owns a different pair.

| Label | Live places |
|---|---|
| `both` | `w:Accepted`, `v:Accepted` |
| `first` | `w:Accepted`, `f:Rejected` |
| `second` | `e:Rejected`, `v:Accepted` |
| `neither` | `e:Rejected`, `f:Rejected` |
| `refused` | `a:Job`, `b:Job` because neither worker started |

Use `if try parallel ... | ...`, `?`, `else label`, `either` or two labels when the same continuation can handle several outcomes. Core checks each incoming path. Calls can dispatch further work, including recursively. No task can detach. A successful sibling's writes persist if the other sibling fails.

Logical scalar inputs get separate snapshots. Shared references and slices can expose scalars, public records, variants and typed stores if every reachable field or element permits sharing. Private records and resources opt in with `derive share`. Core checks their fields too. Opaque host storage, scoped positions and untyped owners do not grant shared access. The [point example](tests/sync/results.vive) lends two workers the same record. An edited or consumed owner needs a distinct slot. Transferring a private record or resource to a worker requires `mobile`, and its stored fields must qualify recursively. Public structural records inherit mobility. Worker calls must be free of reachable faults and use only providers with a concurrent-call contract. See [Core worker admission](../spec/SPEC.md#vc-008) for view captures.

Byte windows separate access to payload bytes. Repeated uses of one descriptor still share its auxiliary stack of saved words. Every receiving formal and its selected callees must leave that stack untouched. This includes saving, restoring, moving and bulk cleanup. A generic call can leave a `sharedBank` requirement for each shared argument. Core checks the selected implementation at instantiation. A separately compiled worker publishes the argument positions whose stacks may change. A worker can still use its own private stack while sharing a caller's byte descriptor.

A [lexical worker](tests/sync/closures.vive) can capture surrounding places. Both closures can read the same scalar. Two closures cannot edit or take the same place. If a closure captures a mandatory job by move, launch refusal leaves that closure ready to run. The parent can invoke it synchronously on the refusal path.

## Return both typed results

Import [tasks.vive](tasks.vive) for automatic cancellation on ordinary worker refusal. Implement `Task` for the nominal job type. The associated types determine its two outcomes.

```vive
impl Task for Job
  type Value = Receipt
  type Error = Job
  run = submit
```

In this example, `submit` takes the job, edits the token and returns a receipt on success or the job on error. Call `task_pair(token, left, right, first, second)` with a token from `cancel_new`. Each job can use its own value and error types. A closure declared as `Task<Value,Error>` may serve as either job when its captures are mobile. Declare each destination as `TaskResult<Value,Error>`. Launch refusal preserves both jobs. Once launched, both jobs run and each result is either `Finished(value)` or `Failed(error)`. Both payloads can own resources. A worker returning an error requests cancellation before publishing its result. Its sibling may already have completed or may check its token and return a cancellation error. The pair retains the caller's token, so it can extend cancellation across nested scopes. [Example](tests/sync/tasks.vive)

The compiler infers a worker-safety obligation for an open generic callback. Each concrete selection must satisfy it. An unrelated implementation using a thread-affine provider does not prevent the safe one from running.

## Schedule independent jobs

Use `task_group` when the number of jobs is known at run time and none needs to wait for another. Each job implements `IndependentTask` and consumes only its own inputs. Here `Request` is a mobile resource that has to be settled on every path.

```vive
impl IndependentTask for Request
  type Value = Request
  type Error = Request
  run = perform

fn batch(edit token:Cancellation, edit jobs:buffer<Request>, workers:word) -> results:slots<TaskResult<Request,Request>>
  invoke task_group<Request,Request,Request> token jobs workers results ?
```

Give the group a positive worker count. It claims jobs from the end of the buffer. Under the job lock, a worker reserves the result slot at the original job index. It releases the lock before running the job and writes the result directly to its reserved slot. Each thread runs many jobs. Splitting the workers into two subgroups keeps launch depth logarithmic. If a thread cannot start, the current thread runs that subgroup's lane. This policy affects the amount of parallelism, never the ownership contract.

| Outcome | What the caller owns |
|---|---|
| Construction refused | The token and original jobs. No results or running work. |
| Joined, including cancellation | The token, the unstarted prefix of `jobs` and one occupied result for each original index from `jobs.len` to the original length, exclusive. |

A failed job requests cancellation. A claim that raced with cancellation may still run. The group checks the token before claiming work and never interrupts a job. Each claimed job publishes either `Finished` or `Failed` at its original index. No result exists for an unclaimed job. The caller can retry that prefix with a fresh token. See [a client that accounts for every payload](tests/sync/tasks.vive). The driver tests refusal at the first and a nested launch, pre-cancellation, and cancellation racing with a claim.

### Reserve a result slot

`destinations<T>` owns fixed storage. Its shared view can issue a
`destination<T>@view` for any vacant index. The ticket carries that index and
requires this exact view, including across calls. The only operations that
settle it are `slots.fill` and `slots.cancel`. The former moves one item into
the reserved slot. The latter makes it vacant again. Neither can refuse.

```vive
fn write<T>(out:ref<destinations<T>>, index:word, take item:T) ! item
  let ticket:destination<T>@out
  slots.claim ticket out index ?
  slots.fill out ticket item
```

Start with `slots.prepare pool capacity ?`, then borrow `out = &pool`. A bad
index, an outstanding claim or a filled slot refuses a new claim. Distinct
workers can use separate views of the same arena if the payload is mobile.
A claim sets one atomic membership byte. Reserved and filled slots both
refuse another claim. Filling writes only the payload. Cancellation clears
the byte. No worker reads a resident or updates a shared count. After join
the [same byte identifies filled cells](../Vive/Core/Destination/History.lean).

Once the last loan ends, `slots.finish results pool` consumes the arena,
counts its filled slots and returns ordinary `slots<T>` with the original
allocation. The [examples](tests/sync/destinations.vive) exercise colliding
claims, cancellation, helper refusal and transfer to joined workers.
The [task-group benchmark](../bench/concurrency/destinations/README.md)
compares the complete operation across library revisions.

Inspect `destinationOwnership` to see which proof applies. For one active
arena, the [Reference proof](../Vive/Core/Reference/FrameOccupancy/Arena/Persistence.lean)
tracks each reserved index and its one live ticket through every worker
step. A deposited payload remains there until recovery returns it at that
index. Either ordinary exit closes the arena. The [worker proof](../Vive/Core/Destination/Steps.lean)
can also check a worker with a supplied view and ticket. It assumes calls
without either preserve the arena. Neither proof guarantees termination
or verifies native synchronization.

## Resource-scoped calls

A lock holder sometimes needs to wait for one particular effect. The
[KV server](../../examples/durable-kv/service/server.vive) needs to sync the
journal before unlocking. Its call gives permission for two effects.

```vive
if try permit[write@store.file,sync@store.file] log.execute(store,view,req,response,n) {
  invoke shared_unlock(held,store,share) either;
  // Reply to the client after releasing the lock.
}
```

Each permission names an input or one of its fields and covers that path’s
descendants. Naming a private field gives no access to its value. In Core,
write `call.permit[write@0.file,sync@0.file]` if the store is argument zero.
The same effect on a socket or a different file fails the check. Projections,
moves, repacking, selected methods, callbacks and both outcomes carry
resource identities. A merge keeps only identities common to all paths.

A trusted C declaration can add `effect sync@fd` after the symbol and optional
callback. `effect pure` promises no effects from the provider itself.
`nowait atomic.load@id` promises a named nonblocking effect. A callback
contributes its own effects, even on a repeated invocation after refusal.
The target must also be worker-safe. An unclassified provider cannot satisfy
a restricted call. Use `isolated` for callbacks that need no interaction.

### Check for deadlock

Use `fn run [deadlock_free](...)` or Core `proc run deadlock_free in ...`
on an entry or method. Each selected implementation inherits the promise.
The checker explores a finite projection of the waits in all branches,
including both exits, cancellation and failure to launch. Ordinary procedures
incur no schedule exploration. [Try two channel orders](../bench/concurrency/network-effects/README.md).

The model knows lock creation, acquisition and release, and one-slot channels
with open, send, receive, selection and close. Unknown waits, possibly
aliased lock orders, blocking channel operations under a held mutex, and
recursion with unknown interactions prevent certification. External locks
share one ordering class. A handle created at an unresolved repeated site
cannot establish two distinct identities.

Use `./dev coverage FILE PROCEDURE --waits` to check a concrete entry,
even without a promise. [The verifier](../Vive/Core/Effects/Control.lean)
reads the checked instructions and identities of the actual provider
arguments. It follows both exits, transfers, callbacks, forks and joins
without using an inferred procedure summary. In a promised entry's
report, `projectedProgress` describes the admission model and `progress`
gives the independent result. Opaque waits and recursive calls can be
unsupported by the independent verifier.

[The execution proof](../Vive/Core/Effects/Execution.lean) rules out a
state where every worker is blocked on a declared wait or pending join.
[Lock dependencies increase in rank](../Vive/Core/Effects/Traces.lean).
Consecutive **interaction** steps with a channel blocked decrease a
second rank. Local instructions can still loop indefinitely.

The model assumes valid handles and input layouts, distinct resources
where their identities differ, private creations, no locks already held
at entry and a provider that obeys the declared wait and return rules.
An external participant can hold a mutex indefinitely. Termination,
starvation, fairness and OS waits are outside the proof.

## What isolation buys

`isolated f(inputs, outputs)?` asks the Core checker for a stronger property than worker safety. A worker-safe provider can be called concurrently and may still wait. An isolated call must have no reachable fault, protocol interaction, unmodeled foreign effects or native storage provider. It can edit the places it receives, allocate ordinary Vive storage, make other isolated computations, and return a typed failure. Slot and loan checks still apply. The inference engine propagates unresolved requirements through generic calls. A package carries the inferred result, including for an opaque worker. Replacing that worker can invalidate isolation even when its C signature and thread-safety declaration stay the same.

Two library policies use this difference. An independent job cannot poll a sibling, reacquire a mutex, or wait for a channel. It never receives the group's cancellation handle. The callback of `shared_with` must also be isolated, so it cannot acquire a second lock or call back into host synchronization while the first lock is held. If the application needs a protected effect such as journal synchronization, use an explicit guard and take responsibility for blocking and lock order. A total Core `fork` may run serially on launch failure only when both actual workers are independent. A fallible `parallel` always retains its unstarted continuation.

The [effect solver](../Vive/Core/CallEffects.lean) propagates exclusions from callees to callers. For a resolved graph, Lean proves that a permitted worker passes the local policy and all its checked call sites retain that permission. Run `./dev coverage FILE ENTRY` to request separate results for worker safety and isolation. The theorem assumes the compiler's reachability and local effect rules, including imported promises. It establishes neither termination nor correctness of the native runtime. [Coverage fields](../design/checked-declarations.md)

## Design sources

- [Concurrent separation logic](https://www.sciencedirect.com/science/article/pii/S0304397506009248) separates the resources each branch may change. Vive represents that distinction with disjoint mutable places, shared reads and checked window splits.
- [Scoped threads](https://doc.rust-lang.org/stable/std/thread/fn.scope.html) give children a bounded borrowing lifetime. Vive's Surface scope also requires each observation to be consumed exactly once. The join is a barrier before the continuation.
- [Scheduling fully strict computations](https://doi.org/10.1145/324133.324234) motivates separating nested lifetimes from worker counts. This library uses a shared queue. It does not implement work stealing or inherit that paper's cost bounds.
- [Ownership types and lock discipline](https://doi.org/10.1145/582419.582440) distinguish safe access from deadlock prevention. Vive uses the stronger local restriction of no nested synchronization in `shared_with`. Arbitrary explicit guard protocols can deadlock.
- [Affine multiparty session types](https://mrg.cs.ox.ac.uk/publications/affine-rust-programming-with-multiparty-session-types/main.pdf) motivate accounting for failure at all peers. Vive supplies [typed two-party sessions](duplex_session.vive) and explicit cancellation outcomes. It has no general multiparty progress or cancellation-termination guarantee.

## Share one owner

Import [sync.vive](sync.vive). The root keeps responsibility for recovering the current value. Each worker gets a separate handle. The payload may itself require explicit settlement.

| Operation | Effect |
|---|---|
| `shared_new(value, root, share)` | Moves a mobile `T` into a mutex-protected cell. Returns `SharedRoot<T>` and `Shared<T>`. Allocation refusal retains `value`. |
| `shared_clone(share, other)` or `shared_acquire(root, other)` | Creates an additional handle. |
| `shared_lock(share, held, value)` | Waits for access, then exchanges the handle for a `SharedGuard<T>` and the current value. |
| `shared_try_lock(share, held, value)` | Same exchange without waiting. Refusal retains `share`. |
| `shared_unlock(held, value, share)` | Publishes the supplied value, consumes the guard and restores the handle. |
| `shared_release(share)` | Consumes one handle. |
| `shared_close(root, value)` | Recovers the payload and destroys the cell once every handle is released. Otherwise retains `root` and refuses. |

For automatic unlock around an isolated callback, implement `SharedEdit` for a context type. Set `Value = T` and bind `apply` to a procedure taking `edit context:Context, edit value:T`. Then call `shared_with(edit share, edit context)`. Both ordinary exits restore the value, retain edits and unlock. The caller sees the same outcome as the callback. [Example](tests/sync/lock.vive)

A guard stays on the thread that locked the mutex and counts as a handle until unlock. Lock and unlock allocate nothing. Settle each guard on both worker exits and release handles before closing the root. Explicit guards are non-reentrant and have no global lock order or fairness guarantee.

## Atomics and cancellation

`atomic_new(initial, atom)` creates an `AtomicWord`. Create independent handles with `atomic_clone` and retire them with `atomic_release`. The last release destroys the allocation. Use `atomic_load`, `atomic_store`, `atomic_exchange`, or `atomic_fetch_add/sub/and/or/xor`. Read-modify-write returns the old word. Arithmetic wraps modulo 2⁶⁴. `atomic_compare_exchange(atom, expected, desired, old)` changes the value exactly when `old == expected`.

`cancel_new` creates a `Cancellation` token. Any clone may call `cancel_request`. A request stays set. `cancel_requested` reads it and `cancel_check` refuses when set. For example, a worker can install an `on fail` cleanup and use `cancel_check(edit token)?` inside its loop. Release each handle with `cancel_release`. A cancellation request cannot interrupt a blocking call. Only the completed join establishes that the worker and its cleanup have finished. Host pthread cancellation remains deferred through protected native entry and join.

## Memory ordering and trust

Writes before launch happen before the child starts. Each worker's writes happen before the parent continues after join. An unlock synchronizes with the next successful lock on the same cell. Successful root close observes all released handles. Public atomic and cancellation operations are sequentially consistent across cells. Concurrent unsynchronized access to the same mutable Vive storage is forbidden. There is no ordering between independent workers beyond these operations and any additional provider contract.

In a package, list `sync` or `tasks` in the standard modules and grant `std@1/sync.vive` in `[native].trust`. For raw native exports, grant `--trust-foreign-module std/sync.vive` to the declaring module, compile [runtime/sync.c](../runtime/sync.c) and link with `-pthread`. The trusted provider manages counts and transports complete buffer descriptors. Vive owns and edits the elements. The reference interpreter can execute the joined control flow sequentially but cannot execute the foreign synchronization provider.

From `core/`, run `python3 std/tests/sync/check.py` after building `vive` and `nativeC`. The [typed results](tests/sync/results.vive), [shared map](tests/sync/store.vive) and [cancellation](tests/sync/stop.vive) examples run with real pthreads and injected launch refusal.
