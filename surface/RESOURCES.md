# General type-checked resource protocols

For runnable resource examples, start with the bounded profiles linked from [Surface README](README.md) and [STATE.md](STATE.md). The catalogue below defines the broader design target.

The resource system must serve **many resource families through shared mechanisms**. SSH remains an important worked example, alongside files, sockets, transactions, tasks, devices and application-defined protocols. This is the Surface design/acceptance contract, not a claim that all these drivers or a Surface checker exist.

The goal is to catch forgotten obligations, invalid state transitions, lost custody, unsafe access and incorrect shutdown before execution where the declared model permits it. Dynamic conditions still need checked outcomes. Model proofs, native driver behavior and remote completion have separate evidence boundaries.

The [buffered-writer control](tests/resources/buffered-writer/README.md) now
qualifies eight two-byte RP-01 histories using existing opaque transitions:
refusal before write retains Dirty/data, while explicit discard and close consume
even on error zero. Actual native bytes/events are independent of scripted public
results. This is a bounded synchronous profile, not complete buffered I/O or
partial-progress handling; [write progress research](../docs/research/write-progress-and-terminal-custody.md)
records the next obligations. A separate known-prefix control now retains only
the unwritten suffix under the same Dirty type and unchanged Source policy;
private symbolic probes and actual native sink/request observations are separate.
The four prefix histories do not qualify arbitrary or unknown write progress.

## One compositional model

Keep these facts independent, following the [recovered value model](../docs/vive/20-vive-2-design.md#values-outcomes-and-responsibility):

| Fact | Question the checker must answer |
| --- | --- |
| Custody and terminal duty | Who owns this obligation, and what must happen before that owner can finish? |
| Access and dependencies | Which storage/parents must stay live, and which reads/edits can coexist? |
| Validity | Can a reset, resize, next-item operation or generation change invalidate this value? |
| Representation | Which identity, backing, pinning, alignment or foreign layout is required? |
| Mobility | May it transfer, share, cross a thread boundary or survive suspension? |
| Outcomes and effects | Which values, owners, pending work and capabilities exist after each result? |

An obligation is not necessarily a memory allocation or file descriptor. A task observation may depend on a scope without borrowing its memory. Two descriptors may require separate closes while sharing one file offset. A cancel acknowledgement may leave a device's write grant live.

## Resource-library contract

A library author supplies a reusable checked protocol and adapter. Application authors use its ordinary API; they should not repeat its state machine or cleanup graph at every call. The spelling of declarations remains a syntax candidate.

Every admitted resource contract must define:

1. Identity and actual backing where relevant, legal states, and when successful acquisition installs custody.
2. Operations' input access, dependencies, state transitions and effects.
3. Ownership and outstanding work on **every** success, refusal, error, cancellation and unknown outcome.
4. Allowed terminal actions and receipts: for example close, rollback, join, unregister-and-drain, return to a pool or authoritative settlement.
5. Fallible/asynchronous terminal policy: whether failure consumes local custody, returns a retry owner or preserves a pending recovery obligation.
6. Parent/child and captured-data dependencies, cleanup ordering, sharing/transfer/suspension rules and any thread affinity.
7. Required host assumptions, dynamic checks, operation/event correlation and quiescence evidence.
8. The Core model/interface and preservation/interference/partition laws needed for admission, plus independent positive/negative and driver tests.

Reuse existing Core operations and checked procedure libraries when they express the contract. A genuinely new primitive/protocol model needs agreement with Core and its required laws. Metadata is a compiler/library interface; it must not imply a mandatory dynamic registry or a large runtime in every program.

## Common checking rules

Acquisition creates responsibility before another fallible action can lose it. Every supported exit must consume it through a valid terminal transition, transfer it through an explicit contract, or return an owned pending/retry value. A plain drop of memory, loss of a variable or copied handle bits is not automatically a terminal protocol action.

Infer routine local state, moves and scoped cleanup. Check both sides of conditionals, loop backedges, calls, task captures and generic containers. Preserve correlations between outcomes and which owners remain live. Public contracts expose the needed responsibility without listing private scratch slots.

Cleanup follows dependency order: release a child lease before destroying its parent; join or establish quiescence before freeing captured backing. Reverse acquisition order is a useful nested case, not a substitute for the dependency graph. Only the active sum arm and initialized aggregate elements own resources. Partially constructed collections must account for both their initialized prefix and any staged temporary.

Terminal failures use the library's declared outcome policy. Do not impose one universal cleanup-error wrapper, silently replace the primary error, blindly retry a consumed handle or discard an unresolved owner. Automatic cleanup must fit the enclosing result/effect/capability contract.

An explicitly long-lived service root may retain resources across requests. It still owns a shutdown/recovery policy. A diverging computation may remain an owner; prefix safety alone does not prove eventual release. Cancellation, progress and finite-time shutdown require their own supported assumptions and checks.

## Resource coverage catalogue

These are required design/acceptance profiles, not separate language features or a list of shipped libraries. Each combines the common rules above with family-specific policy. New families should fit the same contract interface.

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

The [SSH lifecycle contract and complete worked examples](../docs/vive/07-resources-and-ssh.md#ssh-lifecycle-contract) are retained. Add equally concrete examples for the other profiles rather than replacing SSH or multiplying unrelated type systems.

## Required acceptance grid

For every implemented profile, exercise applicable normal return, early return, recoverable error, partial acquisition, failed transition, failed/uncertain finalization, cancellation before and after submission, task transfer, dependent-child cleanup and long-lived owner shutdown. Record non-applicable paths with a reason. Include both accepted code and rejected neighbors with stable diagnostics.

The first multi-family corpus should cover a buffered file, socket half-close, SSH parent/channel, transaction pending outcome, cursor row invalidation, lock/permit policy, scoped task result, callback drain and completion-buffer cancellation. Extend it to every admitted profile. Runtime fault injection checks the driver outcomes the static contract assumes; an interface declaration alone is not that evidence.

| Invalid action | Required checking outcome |
| --- | --- |
| Return while a nonterminal duty is neither discharged nor transferred | Reject the abandoned supported path or synthesize an admitted cleanup path |
| Lose the input after failed acquisition/transition/growth | Reject the inconsistent outcome contract |
| Reuse a moved, closed, returned or invalidated value | Reject at the use with its relevant transition/dependency |
| Free/reset a parent while a child, callback or device can still use it | Reject without admitted completion/quiescence evidence |
| Treat cancellation acknowledgement as proof the target stopped | Reject that state transition for protocols that distinguish the events |
| Drop an observation containing an unaccounted linear result | Require join/recovery or an admitted scope-owned terminal policy |
| Copy a descriptor and infer independent backing from two close tokens | Reject the unsupported alias/access premise |
| Add a library operation without a complete outcome/driver contract | Reject unsupported admission rather than silently weakening checking |

## Typed concurrency and progress

Preserve three distinct capabilities: type-checking concurrent program behavior, parallel execution of compiler checks, and runtime scheduling. Resource correctness includes safe capture/transfer, disjoint mutable footprints, protocol-valid messages, publication ordering and cancel/join custody. Independent body checking must also remain deterministic across worker/cache configurations.

Core already has modeled protocol/session checks and a finite channel-network progress result. Its global-progress and fair-completion theorems apply to the stated reliable capacity-one finite straight-line networks; they are not a proof for arbitrary actors, recursion, lossy networks or unresponsive peers. Preserve that bounded guarantee in Surface and keep broader progress analysis explicit and budgeted. See [Core's guarantee scope](../core/DESIGN.md#concurrency-and-resource-identity) and [Deadlock.lean](../core/Vive/Deadlock.lean).

The owner's ambition of stronger static concurrency checking than Erlang becomes a testable goal: compare rejection of wrong payload/protocol states, invalid custody transfer, conflicting edits, escaped captures and supported wait cycles. Pin Erlang/OTP and its analysis configuration; record rejection, warning, runtime failure and unsupported status per case. Erlang documents dynamic typing and optional specifications consumed by tools such as Dialyzer, whose analysis uses success typings. That establishes a comparison boundary, not a measured Vive superiority claim. [Erlang types](https://www.erlang.org/doc/system/typespec.html), [Dialyzer](https://www.erlang.org/doc/apps/dialyzer/dialyzer.html).

## Evidence and implementation boundary

Current Core covers useful memory/custody, socket, transaction, channel, publication and host-resource models, with native evidence for named subsets. Earlier capture, arena, builder and device/reactor studies keep their own semantics unless explicitly connected to the common machine. The new typed owned-vector slice has a model and source/native tests but does not yet mix with concurrent resource programs or prove its C renderer correct. Keep these distinctions in [FEATURES.md](FEATURES.md) and every profile's acceptance report.

No general Surface protocol declaration/checker or complete SSH/GPU/HTTP/foreign-driver library is implemented by this plan. No type rule can by itself prove an arbitrary remote party responded, a device honored a cancellation, or a process survived power loss. Preserve the strongest supported static guarantees and make the remaining dynamic/host obligations explicit.

The [Core protocol-obligation study](../core/design/protocol-obligations/README.md)
retains a historical counterexample where identical live-field masks erased
named phase distinctions. The current checker rejects that ambiguous frame
declaration; opaque resources such as `ReadJob<ActiveRead>` and
`ReadJob<CancelRequested>` preserve ordinary source distinctions. General
Surface protocol exposure, dynamic operation correlation and native adapter
refinement still need separate work. Preserve phase and instance identity;
physical occupancy alone does not establish a lifecycle transition.

The [Nuclei source study](../docs/research/async-operation-contracts.md) adds concrete cancellation and
driver tests for RP-10/15 and their related profiles. Task termination can precede
external-operation settlement. Target completion can release a backing-access
grant while identity-bearing receipts still require bookkeeping. Abandoned read
data, partial writes and unresolved shutdown require explicit reusable library
policies. These are planned checks, not an implemented Surface async connector.

## Primary design checks

- [Rust `mem::forget`](https://doc.rust-lang.org/std/mem/fn.forget.html): ordinary memory safety does not require every destructor to run; must-finalize responsibilities need their own rules.
- [Linux `close`](https://man7.org/linux/man-pages/man2/close.2.html): a library must specify consumption and error semantics instead of assuming every close error permits retry or proves durability.
- [Core systems examples](../core/design/expressiveness.md): captures, partial construction, stale keys, aliased descriptors and completion I/O motivate reusable contracts.
- [Recovered design](../docs/vive/20-vive-2-design.md): independent value facts, result observations, scoped edits and recovery responsibility.
