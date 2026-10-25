# Resource obligations and the SSH case study

Status: proposed language rules, executable acyclic resource-IR experiment, and controlled fake-resource runtime validation. No real SSH implementation or cryptographic authentication was tested.

## What each mechanism proves

| Mechanism | Useful guarantee | Limit |
| --- | --- | --- |
| Affine ownership | No accidental duplicate owner/use after transfer | May allow abandonment; does not require close |
| Linear/must-finalize obligation | A supported path consumes or explicitly transfers a token | Token operation may fail externally |
| Borrowing | No invalidation while a checked reference is live | Foreign callbacks and unsafe aliases need contracts |
| Typestate | Only declared state transitions and operations are accepted | A dishonest driver can lie about authentication |
| Effect/capability | Interaction and authority are visible at interfaces | Does not prove a server's behavior or liveness |
| RAII/defer-like scope | Cleanup scheduled on supported scope exits | Sync destructors cannot represent all async outcomes |
| Structured tasks | Ordinary child work cannot outlive its owner scope | Cancellation is cooperative; blocking FFI needs an adapter |
| Session types | Can check richer communication order | State explosion, inference and multi-peer protocols add cost; deferred |

Static rules and runtime cleanup must both exist. A resource wrapper is part of the trusted boundary until its implementation is checked. Runtime locks or atomics are still needed for permitted shared state.

## SSH lifecycle contract

States: `Connected` -> `Authenticated` -> channels/operations -> local terminal outcome. Authentication consumes the connected owner and either returns an authenticated owner or finalizes it before returning an error. A channel has its own obligation and a lease on its parent session. Closing a session with a live channel lease is rejected. An explicit owner service may retain a session across requests; request scopes borrow it through an owner task or a declared safe shared wrapper.

Every successful acquisition registers an obligation before later fallible work. Cleanup unwinds in reverse dependency order: channel, then session. Failed authentication closes the connected session. Partial channel creation is cleaned by the acquiring implementation before it returns an error. An exported owner transfers the token and is checked against the return contract. Resource copying and unchecked detachment are forbidden in safe code.

## Accepted proposed source

The example package deliberately gives all SSH calls the same `CleanupError[SshError]` error type; `?` therefore requires no implicit conversion. These imports and types are proposed APIs, not installed libraries.

```vive
module examples.probe;
import std.ssh;
import std.net;

pub async fn probe(host: &net.Host, key: &ssh.Key)
    -> Result[Bytes, CleanupError[ssh.Error]] !{net, alloc, clock} {
    using connected = (await ssh.connect(host))?;
    using session = (await ssh.authenticate(own connected, key))?;
    using channel = (await ssh.open_channel(&session))?;
    let response = (await ssh.execute(&mut channel, "uptime"))?;
    return Ok(own response);
}
```

The source return expression is evaluated before teardown. The compiler lowers all supported exits to cleanup blocks. Successful work is not returned as success if cleanup produces an error. For early return or a work error, retain the primary outcome and append cleanup failures deterministically rather than throwing a second error that hides the first.

## Rejected proposed programs and diagnostics

| Action | Expected diagnostic | Reason |
| --- | --- | --- |
| Execute on `Session[Connected]` | `R003: session is not authenticated` | Invalid state |
| Use binding after `close(own session)` | `R002: owner was consumed` | Use after close |
| `using duplicate = session` without transfer | `R004: resource cannot be copied` | Duplicate ownership |
| Raw acquired owner reaches return without registration/transfer | `R001: cleanup obligation remains` | Abandoned path |
| Close while channel lease is live | `R005: dependent resource remains` | Parent lifetime |
| Capture borrowed session in detached child | `R006: borrowed resource escapes owner scope` | Task escape |
| Move a `using` owner into a function without ownership contract | `R007: transfer target lacks an ownership contract` | Lost obligation |
| Return owner from a function declaring only `Bytes` | `R008: exported resource not declared` | Untracked long-lived resource |

```vive
module examples.invalid;
import std.ssh;
import std.net;

pub async fn invalid(host: &net.Host) -> Result[(), CleanupError[ssh.Error]]
    !{net, alloc, clock} {
    using session = (await ssh.connect(host))?;
    (await ssh.execute(&mut session, "uptime"))?;
    return Ok(());
}
```

Expected R003: the operation requires an authenticated channel; the connected session does not satisfy that type. The resource-IR experiment tests the state error, not parsing/type-checking of this proposed source.

## Concurrency and long-lived owners

Move an authenticated session into a scoped owner task if its driver declares `Transfer`; the parent binding becomes unusable. Join the task before its surrounding resource scope ends. A task may return a new owner only through its declared result, which the receiving scope immediately registers. Sharing requires a wrapper with a concrete synchronization/protocol contract. Do not infer `Share` from the fact that the native handle fits into an integer.

Detached tasks are excluded from the initial safe surface. Long-lived servers use a service root whose shutdown awaits child cancellation and connection cleanup. Shutdown timeouts produce terminal outcomes with local abort fallback. A deliberately permanent connection still has a named owner and an operational shutdown policy; forgetting it is not the policy.

## Cancellation, failures and external assumptions

The parent requests cancellation, waits for child cleanup, then releases parent resources. Cleanup is shielded from repeated caller cancellation only until its finite deadline. A timeout invokes local abort, removes local handle ownership, and reports that remote completion is unknown. Close failure may instead yield a typed retry owner when the package contract permits it; that owner must be registered by the caller. No path silently discards it.

Recoverable value errors and supported early returns execute cleanup. The initial language has no exception unwinding mechanism. Abort, trap, process kill, power failure, kernel failure, and network partitions are explicitly outside the static completion guarantee. FFI must not unwind across the boundary. A remote SSH server may retain a session after local cleanup; only protocol/runtime observations can establish more.

## Other resource policies

Files need close/flush distinctions; transactions need commit versus rollback; locks need scope-bound release; subprocesses need terminate/wait and pipe ownership; temporary files need deletion policy; GPU buffers need device completion before reclamation; background tasks need cancel/join. These share obligation tracking but require different library state machines and error types. Never route all of them through a universal infallible destructor.

## Prototype validation boundary

`experiments/resources.py` checks explicit acyclic JSON control-flow graphs, including both branches of a return, moves, authentication, parent/channel order, transfer contracts, and cleanup registration. It rejects cycles as unsupported rather than claiming a fixed-point analysis. `experiments/ssh_faults.py` runs a fake session/channel with injected acquisition, authentication, work, close, timeout and cancellation failures. It checks local handle accounting and recorded close attempts/outcomes. Neither proves full borrow soundness, async compiler lowering, real SSH security, race freedom, or remote disposal.

Run `./vive experiment resources` and read [the generated results](results/resources.json). The examples and diagnostics are independently expected fixtures. A future production checker must include loops, join-state reconciliation, exceptions if supported, callbacks, partial aggregates, reentrancy, arena resets, safe sharing, and malformed FFI values.
