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

Logical scalar inputs get separate snapshots. Shared incoming references and slices can expose any Core scalar, including a narrow integer. An edited or consumed owner needs a distinct slot. A private record or resource crossing a worker boundary must declare `mobile`, and its stored fields must qualify recursively. Public structural records inherit mobility. Worker calls must be free of reachable faults and use only providers with a concurrent-call contract. See [Core worker admission](../spec/SPEC.md#vc-008) for view captures.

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

For automatic unlock, implement `SharedEdit` for a context type. Set `Value = T` and bind `apply` to a procedure taking `edit context:Context, edit value:T`. Then call `shared_with(edit share, edit context)`. Both ordinary exits restore the value, retain edits and unlock. The caller sees the same outcome as the callback. [Example](tests/sync/lock.vive)

A guard stays on the thread that locked the mutex and counts as a handle until unlock. Lock and unlock allocate nothing. Settle each guard on both worker exits and release handles before closing the root. There is no reentrant lock, deadlock prevention or fairness guarantee.

## Atomics and cancellation

`atomic_new(initial, atom)` creates an `AtomicWord`. Create independent handles with `atomic_clone` and retire them with `atomic_release`. The last release destroys the allocation. Use `atomic_load`, `atomic_store`, `atomic_exchange`, or `atomic_fetch_add/sub/and/or/xor`. Read-modify-write returns the old word. Arithmetic wraps modulo 2⁶⁴. `atomic_compare_exchange(atom, expected, desired, old)` changes the value exactly when `old == expected`.

`cancel_new` creates a `Cancellation` token. Any clone may call `cancel_request`. A request stays set. `cancel_requested` reads it and `cancel_check` refuses when set. For example, a worker can install an `on fail` cleanup and use `cancel_check(edit token)?` inside its loop. Release each handle with `cancel_release`. A cancellation request cannot interrupt a blocking call. Only the completed join establishes that the worker and its cleanup have finished. Host pthread cancellation remains deferred through protected native entry and join.

## Memory ordering and trust

Writes before launch happen before the child starts. Each worker's writes happen before the parent continues after join. An unlock synchronizes with the next successful lock on the same cell. Successful root close observes all released handles. Public atomic and cancellation operations are sequentially consistent across cells. Concurrent unsynchronized access to the same mutable Vive storage is forbidden. There is no ordering between independent workers beyond these operations and any additional provider contract.

In a package, list `sync` or `tasks` in the standard modules and grant `std@1/sync.vive` in `[native].trust`. For raw native exports, grant `--trust-foreign-module std/sync.vive` to the declaring module, compile [runtime/sync.c](../runtime/sync.c) and link with `-pthread`. The trusted provider manages counts and transports complete buffer descriptors. Vive owns and edits the elements. The reference interpreter can execute the joined control flow sequentially but cannot execute the foreign synchronization provider.

From `core/`, run `python3 std/tests/sync/check.py` after building `vive` and `nativeC`. The [typed results](tests/sync/results.vive), [shared map](tests/sync/store.vive) and [cancellation](tests/sync/stop.vive) examples run with real pthreads and injected launch refusal.
