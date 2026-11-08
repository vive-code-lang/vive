# Checked operations before an async runtime

Nuclei source study · 2026-10-28 · proposed S1/S5/S6 work

Vive can reduce repeated lifecycle code by making operation obligations part of
reusable, checked library contracts. Surface would infer the routine transitions
and cleanup paths; Core would preserve custody, access, phase and identity; an
optional adapter would supply actual operating-system observations. This is a
research direction, not an implemented Surface async feature or a runtime choice.

The study inspects Nuclei at
[`690c9376`](https://github.com/vertexclique/nuclei/tree/690c937610d2ae17e14fc1bf34007dbc14ba83f3),
whose manifest says 0.5.0 and whose changelog marks it unreleased. Older 0.4
documentation describes a different architecture. Collection bindings and named callable composition now have finite qualification.
The [first independent operation corpus](operation-contracts.md) turns this study
into prospective S1 obligations; Surface and real OS adapters remain future work.

## The useful distinction

An async operation has several obligations with different lifetimes:

| Fact | What it establishes | What it does not establish |
| --- | --- | --- |
| Request cancelled before submission | The adapter withdrew work that never reached the device | A submitted request stopped |
| Cancellation requested or acknowledged | The cancellation protocol advanced | The target stopped accessing its buffer |
| Task terminated | Its executable future finished or was destroyed | Work transferred to a driver settled |
| Target terminal evidence | The device no longer uses the backing under this adapter's contract | All delayed identity-bearing receipts have been retired |
| Local transfer progress | A measured prefix was accepted by the local operation | Remote receipt, durable storage or application commitment |
| Observation dropped | The caller no longer wants a result | Its owner or outstanding protocol duty disappeared |

Buffer access, operation identity, task observation and external effects should
remain distinct facts. A library can hide their repetitive plumbing without
hiding failure policy. The compiler must reject unsupported transitions, not
invent completion because an agent wrote less code.

### Process identity: another concrete contract boundary

The Surface qualification tooling exposed a source-level counterexample in its
historical subprocess helper: a background `communicate` can reap the leader
while the caller enters group cleanup. A later signal using that released numeric
identity is not justified by the original ownership. No actual PID-reuse incident
was observed. The separate [Linux helper](../../surface/tests/cross_layer/LINUX-PROCESSES.md)
at `fb8bf7aeb` keeps IO workers from reaping and passes twelve deterministic fake
tests. The separately bounded [OS smoke](../../surface/tests/cross_layer/process-smoke/README.md)
now passes; its scope remains distinct from general request-tree cleanup.

For the prospective S1 process profile, keep these facts distinct:

| Fact | Remaining obligation |
| --- | --- |
| Leader exit observed without reaping | Settle any remaining group action while identity authority is retained |
| Output pipe closed or drained | Establish process/group status separately |
| Cancellation or group signal requested | Obtain the adapter's actual settlement evidence |
| Leader reaped | Do not signal a saved numeric identity as though ownership remained |

Linux permits exit observation without reaping. Its non-recycled-child guarantee
also depends on signal flags and exclusive reaping, not just a local handle's
type. A future checked adapter must account for those ambient capabilities or
state the trusted boundary; a foreign global reaper cannot be made safe by
shortening source syntax. [waitid semantics](https://man7.org/linux/man-pages/man2/waitpid.2.html),
[identity conditions](https://man7.org/linux/man-pages/man2/pidfd_open.2.html).

Use the descendant-held-pipe, interruption and already-exited-leader cases as
S5 adapter holdouts. This adds a research case to the existing S1/S5 sequence;
it selects no portable runtime, new Core operation or Surface process syntax.

### Nested requests: parent exit does not settle child work

A second source review on 2026-11-08 found a cancellation gap in the custody
qualification tooling. The [outer helper](https://github.com/vive-code-lang/vive/blob/6861d291e8555c7aff020eef00c99961dff605e4/surface/tools/linux_processes.py#L52)
starts a worker session and kills that worker group on timeout or interruption.
The [captured query supervisor](https://github.com/vive-code-lang/vive/blob/eff28c08313aff05e133bcaa17e673047f3c84f8/surface/tools/sealed_query.py#L224)
starts its query in another session. Its deadline and cleanup run in the worker.
These remain separately owned scopes even though one process launched the other.
Python's [`start_new_session` contract](https://docs.python.org/3.12/library/subprocess.html#subprocess.Popen),
Linux [`setsid`](https://man7.org/linux/man-pages/man2/setsid.2.html) and
[group signalling](https://man7.org/linux/man-pages/man2/kill.2.html) explain the
boundary: signalling one group does not select a new group created below it.

If the outer helper kills the worker before its query cleanup, the query can
outlive that supervisor. The query's 120-second limit is enforced by the Python
parent; it is not a timer independently installed in the native query. A hard
kill cannot run that parent's cleanup handler.
[Linux signal semantics](https://man7.org/linux/man-pages/man7/signal.7.html)
therefore support a source-level counterexample, not evidence of an observed
orphaned query. No runtime cancellation incident was reproduced in this review.
Closing a pipe or waiting for only the worker supplies no missing settlement.

| Observation | Duty still requiring evidence |
| --- | --- |
| Worker group signalled | Settle any separately owned query session |
| Worker reaped | Observe the query's termination through owned identity |
| Ordinary query call completes | Preserve interruption/failure cases as separate gates |

For S1, add this transfer boundary to the process-resource histories: launching
work in another session must retain an explicit cleanup/observation obligation.
For S5, freeze three controlled OS cases before implementation: adjacent normal
completion, outer timeout after verified query readiness, and interruption after
the same readiness. A quiet query-shaped fixture needs a self-termination
fallback and an isolated supervisor with kernel-established ownership for every
wait and cleanup. An unowned PID or command-line match is insufficient.

Evaluate request-wide containment or independently supervised child ownership
before claiming robust cancellation. Cooperative signalling can help Python
unwind but needs its own hard-fallback analysis. Any change to the captured query
requires a new approval/profile; preserve historical `865b`/`091` bytes and
receipts. The completed stdin-runner positives establish their selected success
path with group-scoped limits. They cannot establish request-wide cleanup,
native correctness, new language admission or the minimum agent-cost target.

The [focused follow-up](query-cancellation-ownership.md) compares a parent-death
wrapper, dedicated supervision and delegated cgroup containment. Its six proposed
leaf controls retain thread/exec/credential limits and require a new approval;
no mechanism has been implemented or exercised.

## Findings from the implementation

**Submission and cancellation.** `ShardRing` retains an operation and its backing
while the kernel can use it. Queued, unsubmitted work can be withdrawn locally.
Submitted work remains until its final target completion; multishot completions
with `MORE` retain the operation. Cancellation completions use a token intended
to be ignored instead of correlated with the target. The first Vive adapter
candidate should preserve Reactor's existing correlated target/cancel tags;
copying Nuclei's anonymous acknowledgement scheme into that model would leave
identities waiting for a missing receipt. An alternative receipt profile needs
its own justification and proof. [Submission, cancellation and completion](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/shard/ring.rs#L147-L337),
[cancellation token](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/shard/ring.rs#L555-L569).

**Abandoned reads.** Dropping an owned-read future defers abandonment to the
source. Completed bytes can become read-ahead while source identity remains
valid; stale-epoch results can be discarded. The caller's allocation becomes
source-owned read-ahead rather than being returned automatically, and an
outstanding read can retain it indefinitely. Vive needs an explicit library
policy: preserve bytes, return an owned recovery result, complete under another
owner's custody, or permit discard. State each policy's validity and shutdown
conditions in the contract agents retrieve.
Ordinary borrowed reads and owned-buffer reads also have different copy costs.
[Read future](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/io/source/read/calls.rs#L199-L226),
[completion handling](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/io/source/read/ops.rs#L233-L255).

**Partial writes.** The driver counts sent bytes and can continue a started write
after its observer disappears. An error or zero-length completion can still end
it after earlier progress. The `RingLent` model includes partial successful sends
and cancellation, but no general transport-error transition. Its conditional
whole-or-withdrawn property is not network transactionality. Windows deliberately
avoids cancelling TCP sends because a cancellation result can obscure progress.
Vive must preserve a known prefix or uncertainty and avoid blind whole-buffer
retries. [Write result handling](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/io/source/write/ops.rs#L203-L246),
[Windows policy](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/io/source/port.rs#L880-L906),
[model transitions](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/proofs/tla/ring/RingLent.tla#L53-L103).

The public owned-write result loses the accumulated byte count on error: it
returns the error and buffer, not `sent`. A failed abandoned write can also
become a persistent failure reported to later writers. These are limitations to
address, not capabilities inherited from Nuclei. Return known local progress
when the adapter can establish it, otherwise explicit uncertainty. Expose the
failed stream phase and operation provenance. The Windows explanation is the
implementation's rationale, not a locally verified platform result.
[Result and abandoned-error handling](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/io/source/write.rs#L440-L548).

**Task cancellation and shutdown.** `Task::cancel` waits for future destruction.
That future's I/O can have transferred to the driver. Ring shutdown attempts to
drain work for a bounded interval, then deliberately retains stuck operation
memory and associated state. Safety and eventual reclamation are different
claims. Vive should expose settled, transferred-to-supervisor and unresolved
shutdown outcomes. It cannot guarantee both bounded shutdown and unconditional
reclamation against a device that retains access indefinitely.
[Task cancellation](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/task/join.rs#L65-L88),
[shutdown retention](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/shard/ring.rs#L471-L572).

Handle destruction can spawn a detached linger task for unsent data, discard
its timeout/error result and initiate close. Outside an active runtime, that
spawn can initialize the process default runtime or panic if it cannot start.
Vive's proposed policy requires an already authorized receiving owner for pending
work; cleanup must not implicitly create a scheduler or erase a flush failure.
That owner accounts for completion, errors and shutdown. This describes the
control flow, not a guarantee that every remaining byte disappears at a deadline.
[Handle destruction](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/io/handle.rs#L267-L323),
[default runtime](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/runtime.rs#L525-L550).

**Identity reuse.** Nuclei's operation slab uses a wrapping 32-bit generation.
This is not a demonstrated runtime vulnerability: a stale event must also
survive the terminal-completion discipline. Vive's Reactor model retires slots
on exhaustion. Preserve that assumption, or justify a safe reuse epoch with
explicit evidence; do not silently substitute wrapping counters.
[Slab generation handling](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/syscore/linux/iouring/ops.rs#L49-L88).

**Bounds and costs.** A capped buffer pool does not bound task blocks, pending
operations, caller-owned memory, descriptors or separately registered receive
buffers. A service budget must account for every retained category, including
unsettled shutdown work. Nuclei's warm zero-allocation checks measure the
executing thread with warmed caches; they do not establish zero startup
allocation or bounded process memory. [Pool admission](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/buf/mod.rs#L337-L372),
[allocation measurement scope](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/tests/zero_alloc.rs#L1-L87).

Include cancellation completions and multishot bursts in queue accounting.
Nuclei requires `IORING_FEAT_NODROP` and drains overflow, so simplistic capacity
comments are not evidence of lost completions. Reserved tags should be disjoint
from all operation families by construction. The intended ignored token has an
abstract collision at the exit slab's extreme index; practical reachability and
security impact were not established. These motivate Vive boundary tests, not
an exploit claim. [Required ring features](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/syscore/linux/iouring/ring/mod.rs#L194-L198),
[overflow handling](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/park/ring.rs#L142-L164).

## Build on Vive's existing foundations

| Existing work | Reuse | Remaining bridge |
| --- | --- | --- |
| [Reactor](../../core/Vive/Reactor.lean), [DeviceGrants](../../core/Vive/DeviceGrants.lean) | Receipt ordering, finite identities, cancellation preserving device grants, target completion ending access | Preserve these distinctions in source contracts and validate a real adapter |
| [Capture](../../core/Vive/Capture.lean), [TaskProtocol](../../core/Vive/TaskProtocol.lean) | Modeled capture escape and cleanup obligations distinct from task exit | Scoped source lowering, linear-result recovery and driver-held backing |
| [Protocol obligations](../../core/design/protocol-obligations/README.md) | Current checker rejects duplicate-shape frame phases; opaque resource phase parameters preserve source distinctions | General Surface protocol exposure and dynamic operation correlation |
| [Scripted owned read](../../core/bench/resource/owned-read/README.md) | Checked source keeps backing through acknowledgement-first and returns it on target-first while retaining the late-ack identity | Reviewed Surface profile, actual external grant and real device/OS adapter remain open |
| [Deadlock](../../core/Vive/Deadlock.lean) | Stated finite, reliable, capacity-one straight-line network progress result | No general actor, arbitrary recursion or unresponsive-device liveness claim |

These are different model/source/native profiles. Linking their documentation
does not produce a proof that a native runtime refines them. Preserve SF-001
through SF-009 and the scoped-work guarantees in [FEATURES.md](../../surface/FEATURES.md),
plus RP-01/02/09/10/11/13/14/15/17/20/23 in [RESOURCES.md](../../surface/RESOURCES.md).
SSH remains an intact application of the general resource model.

## Fit within the existing milestones

| Milestone | Work | Required exit evidence |
| --- | --- | --- |
| S1: contract corpus | Version operation contracts; freeze test histories, observation policies and adapter assumptions before implementation | Independent success/refusal/pending outcomes, misuse neighbors and reachable positive schedules |
| S2: current connectors | Explicit collection instances and opt-in named-library composition now have finite qualification | Preserve vector allocator, FIFO and nominal/module holdouts; neither the token gate nor an async connector is established |
| S5: first operation slice | Reuse the published Core scripted owned read; add a separately reviewed Surface contract with explicit pending custody | Surface → checked Core → Reference/native scripted adapter; custody/correlation mutations detected; no OS claim |
| S5: real adapter | Connect the qualified contract to one backend, then scoped task/observation handling with one worker | Actual OS completion, timeout and refusal cases with native backing observers; model and host evidence remain distinct |
| S5: expansion | Partial writes, multiple operation identities, callback drain, bounded channels/permits; later multishot and cross-shard transfer | Separate profile admission, native faults and stated progress assumptions |
| S6: size and execution | Optional local/sharded executors, shared continuation/drop code and bounded specialization | Matched full deployments, startup/RSS, throughput/p99, allocation and compile-cost evidence |
| S3/S7: acceptance | Repeat agent tasks after the resource profile works; later apply it to application parity | Count teaching, interfaces, adapters, retries and failures; the minimum 2x and application-size gates remain open |

Surface owns compact intent, inference, diagnostics and preservation of explicit
recovery choices. Core owns checked transitions and admission. Libraries own
reusable settlement policies; adapters own accurate operating-system evidence.
Coordinate new Core contracts with its owners before depending on them. The
first owned-buffer experiment does not authorize a general task runtime or
automatic asynchronous cleanup under the current synchronous finalizer rule.

The scripted adapter is a prerequisite, not final acceptance. Review how an
exclusive backing grant crosses the actual source interface. `DeviceGrants`
contains Lean model functions, not a source/native ABI. The earlier read-job
example wraps trusted foreign operations without such a buffer grant. The newer
scripted owned-read source below is a stronger Core prerequisite, while the
Surface connector and external grant still need implementation, independent
observations and an explicit correspondence argument. First histories cover normal completion,
both target/ack orders, withdrawal before submission, stale/foreign/duplicate
tags, generation exhaustion and missing completion at shutdown. Record access
rights and remaining identity after every event, not just the final word.


## Follow-up: the Core scripted prerequisite now exists

A subsequent source inspection at Vive `0114c3b4` reviewed the owned-read work
published after this Nuclei study. This follow-up does not change the original
Nuclei pin or imply another Claude review or local execution. The checked
[library](../../core/bench/resource/owned-read/protocol.vive) owns the buffer in
its pending read state. Acknowledgement-first keeps it there; target-first
returns the backing while a separate `LateAck` obligation keeps the request ID
occupied. Exact descriptor anchors prevent substitution by an equal empty sibling.
Generation exhaustion retires the identity instead of wrapping it.

[Source-linked proofs](../../core/bench/resource/owned-read/Source.lean) cover the
actual generation comparison and recycling instruction sequences. Five checked
procedure interfaces agree with Reactor's receipt ordering. A separate Reactor
proof retains identity and the modeled device grant as required. Interface
agreement is not a simulation of the whole library, and none of these results
proves C rendering, device quiescence or an OS adapter. The fixture carries kind
and generation separately; a one-slot backend using Reactor's single-word tag
reserves a kind bit and must cap generations at `2^63−1`.

The [Core report](../../core/bench/resource/owned-read/README.md) describes frozen
histories, eleven paired admission controls and five admitted policy mutants,
with Reference/native observations. Those execution counts are Core-reported,
not rerun by this research follow-up. Its separately reported native intermediate
instrumentation needs its own diagnostic receipts; the inspected committed
runner supplies final native allocation observations and intermediate Reference
checkpoints.

Keep three boundaries explicit. Submission refusal does not test withdrawal of
already queued work. `stop_observing` returns pending custody synchronously;
the shutdown tape later performs an explicitly marked drain, without proving
bounded shutdown or eventual completion. The scripted target writes its own
result: no external writer exercises a device grant. Raw event authenticity,
submission races, target errors/EOF/short reads, budget exhaustion and a missing
terminal completion remain adapter obligations.

Surface's current instance bridge deliberately excludes this anchored,
phase-indexed combination of operation, receipt, descriptor and split
buffer/identity results. Add a reviewed profile and independent Surface histories;
do not widen the synchronous finalizer rule to pretend it can settle pending
I/O. S5 remains incomplete. The newly published scoped-task and linear-result
fixtures are further review leads, not acceptance of their composition with
this operation protocol.

## Independent tests before implementation

Freeze expectations independently of the implementation and compare the entire
flow, not just agreement between two renderings of the same wrong program.

1. Withdraw before submission versus cancel after submission. A mutation that
   frees on cancellation acknowledgement must fail the backing observer.
2. Both receipt orders where applicable; duplicate, foreign, stale and exhausted
   identities. Reject slot-only matching and use the actual backend's event rules.
3. Drop an observer or terminate its task while I/O remains active. Reject parent
   reuse/free until the required access evidence arrives.
4. Complete an abandoned read after data arrived. Preserve exact bytes under the
   selected policy; catch lost bytes and duplicate delivery.
5. Follow a partial write with an error or timeout. Preserve progress/uncertainty;
   catch a deliberately duplicated prefix from retrying the whole buffer.
6. Exhaust each buffer/task/operation/queue budget, cancel a waiter and fail a
   multi-budget acquisition. Catch leaked, duplicated or bypassed permits.
7. Reuse a descriptor, close during submission and refuse a backend request.
   Catch premature close and settlement of the wrong operation.
8. Withhold terminal completion during shutdown. Require explicit retained
   responsibility; reject treating the expiration of a wait as completed cleanup.

Model checking should require counterexample-producing mutations and positive
reachability witnesses. Lean supplies theorems over named transitions; bounded
schedule exploration and weak-memory checking have different scopes; native
observers test the adapter assumptions. Nuclei's
[proof inventory](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/proofs/README.md#what-is-not-checked)
is useful precedent, not evidence that Vive has completed those checks.

## Keep runtime costs optional

Compare three deployment profiles: a pure synchronous kernel with no scheduler,
a bounded local executor with one backend, and an optional sharded service.
Nuclei already supports zero worker threads, so it is a meaningful local
baseline as well as a sharding example. Zero workers does not exclude its
blocking pool or fallback work. Environment configuration can override its
programmatic backend choice; pin both in comparisons.
[Worker configuration](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/runtime.rs#L136-L162),
[backend precedence](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/backend.rs#L108-L140).

Thread-local ownership may reduce coordination, but cross-thread wakers still
require sound synchronization. Compiler-known lifetimes do not automatically
remove atomics, pinning or heap allocation. Measure continuation sharing against
per-task specialization, including vtables, drop code, retained generic bodies,
metadata and compile cost. Count backend fallback and optional service roots in
complete installed bytes. [Task layout and vtables](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/task/raw.rs#L46-L118),
[backend selection](https://github.com/vertexclique/nuclei/blob/690c937610d2ae17e14fc1bf34007dbc14ba83f3/src/rt/backend.rs#L100-L133).

Defer a mechanism that needs hidden outstanding work, weakens outcome contracts,
adds scheduler code to pure kernels, or increases complete size without a
measured workload benefit. Keep existing-language/tooling controls strong.
There is no measured Nuclei-versus-Vive speed, binary-size or agent-token win.

## Review and execution scope

A dedicated source reviewer traced the paths above. Its three unchanged
standalone operation-slab tests passed with Rust 1.87.0. One separate boundary
probe deliberately set a slot to the maximum generation and confirmed token
repetition on reuse; it did not demonstrate a reachable stale kernel event.
The full crate requires Rust 1.99 in its inspected manifest, so the full runtime,
OS matrix, benchmarks, TLA, Loom and Lean checks were not run locally.
No upstream source or generated runtime artifact is vendored into Vive.

Claude Opus 5.5 independently reviewed the handoff at **xhigh**, read the pinned
source and returned an advisory critique. It ran no tests. The primary reviewer
and research agent checked its material additions: lost write counts, implicit
runtime startup, conditional read preservation and backend limits. Consolidation
preserves the correlated receipt profile, inserts scripted tests before an OS
adapter, and keeps known progress separate from uncertainty. Follow-up inspection
also retained Nuclei's no-drop/overflow safeguards and corrected the distinction
between a Lean model and a callable source interface. Agreement is not proof or
performance evidence; unresolved host assumptions stay explicit.

This research changes the implementation plan only. It does not alter either
language specification, the VC contracts, source-lock review, or D40 admission.
