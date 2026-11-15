# Query cancellation and retained process ownership

The 2026-11-15 [Linux qualification](../../surface/tests/context/query-settlement/README.md)
implemented and exercised the direct-leaf design below. It includes a real
metadata query under ordinary and optimized Python. The original 2026-11-08
review follows; its proposed bounds and alternative mechanisms remain useful.

The [nested-request review](async-operation-contracts.md#nested-requests-parent-exit-does-not-settle-child-work)
shows why a worker-group kill cannot settle a query in another session. Its
Python parent owns the query deadline and cleanup; killing that parent can
bypass both. No orphan incident was reproduced. The completed two-worker
[stdin success gate](../../surface/tests/context/custody-runner/summary.json)
qualifies its success path, with cancellation still open.

## Candidate to test

For the selected metadata-query leaf, first investigate an explicit exec wrapper
that arms `PR_SET_PDEATHSIG(SIGKILL)` and checks the expected parent afterward.
The intended claim is termination of that direct leaf under a fixed
parent-lifetime and credential contract. It does not cover arbitrary descendants,
reaping or isolation. These are alternative research scopes:

| Mechanism | Useful coverage | Required boundary |
| --- | --- | --- |
| Parent-death wrapper | A selected direct query in another session | Preserve parent-thread and exec/credential assumptions; qualify the actual leaf |
| Dedicated supervisor/subreaper | Owned orphans, including separate sessions | Supervisor survives worker cancellation, establishes child ownership, signals and waits |
| Delegated request cgroup | Processes retained in the selected subtree | Authorized delegation, placement before spawning, no permitted escape, explicit completion/waits |

Linux sends the parent-death signal for the creating thread's termination.
Setup is not retroactive. Fork clears the child's setting; ordinary exec
preserves it, while privileged-file exec and specified credential changes clear
it. The proposed wrapper must reject setup errors and a wrong parent before
exec. The launch must supply its expected parent identity while still owning it;
sampling only inside an already-orphaned child is insufficient.
[Parent-death interface](https://man7.org/linux/man-pages/man2/PR_SET_PDEATHSIG.2const.html)

There is a narrower race: Linux v6.8 first reparents to a surviving thread in the
same process, and `getppid` reports that parent's thread-group ID. Our inference
is that a process-ID comparison cannot detect creator-thread death before arming
if a sibling survives. The proposed leaf trial therefore needs an explicit
single lifetime-governing creator thread; it cannot claim support for arbitrary
thread callers. This versioned source reading is not a qualification of the
installed kernel.
[Reparenting](https://github.com/torvalds/linux/blob/v6.8/kernel/exit.c#L580-L677),
[getppid](https://github.com/torvalds/linux/blob/v6.8/kernel/sys.c#L928-L936)

Use an explicit wrapper rather than Python `preexec_fn`, which is unsafe with
threads. The current content-only memfd capture does not copy the original
filesystem inode's privileged metadata; nevertheless the query's own future
forks or credential changes remain unqualified. Test signal state across the
actual unprivileged memfd exec instead of inferring it from a stored build
record. [Python process contract](https://docs.python.org/3.12/library/subprocess.html#subprocess.Popen),
[memfd creation](https://man7.org/linux/man-pages/man2/memfd_create.2.html)

A subreaper makes adopted descendants waitable; adoption does not terminate
them. Keep it dedicated and outside the worker group being killed. Kernel
parentage and stable owned identities must precede signals; a matching command
line or stale numeric PID grants no authority.
[Subreaper contract](https://man7.org/linux/man-pages/man2/PR_SET_CHILD_SUBREAPER.2const.html)

Cgroup children inherit placement at fork; moving their parent later does not
move existing descendants. A delegated non-threaded subtree can use
`cgroup.kill`, which addresses concurrent forks and migrations during the kill.
Permissions and prevention of later escape need selection. Live-member emptiness
is separate from owned waits and a bounded termination guarantee.
[Kernel cgroup-v2 contract](https://docs.kernel.org/admin-guide/cgroup-v2.html)

## Independent mechanism packet before a changed capture

Freeze wrapper, probe and observer source, complete expected streams and
exit/signal statuses before building or running. Use an isolated owning observer
with kernel-established child association, no foreign reaper, explicit SIGCHLD
policy, non-reaping observations and final waits. Give every fixture an
independent self-termination fallback. Readiness handshakes select the event;
sleeps, pipe closure and worker exit are insufficient evidence.

| Case | Observation required |
| --- | --- |
| Normal completion | Armed query returns its exact result; owned waits finish; unchanged transport neighbor passes |
| Outer timeout | Query readiness precedes timeout; independently observe and wait for the separate leaf |
| Outer interruption | Interrupt only the trial's owned runner after readiness; preserve first cause and partial streams, then owned waits |
| Wrong parent | Wrapper refuses before query exec; no query-ready marker |
| Creator dies before arming | A handshake forces the order; post-arm check refuses, while the live-parent neighbor admits |
| Actual exec boundary | Memfd-executed benign probe reports the armed signal; parent death terminates it; unarmed negative distinguishes the mechanism |

A creator-thread-exits/sibling-survives case is additionally required for a
multithreaded-parent claim. A forked-grandchild negative and containment gate are
required for arbitrary trees. The six leaf cases establish neither larger claim.
No privileged file setup or unowned process signalling is needed.

After this mechanism packet, select a **new** query source/capture approval and
small known-provider normal/cancellation gate. Preserve historical `865b`/`091`
bytes, source labels, diagnostics and evidence. Do not repair their history in
place. No portable default, native theorem, latency improvement, deployment-size
win or agent-token gain follows from this design review.

## Development-plan connection

S1 keeps task exit, cancellation request and outstanding-work settlement as
separate duties. S5 first tests the selected OS mechanism, then the real adapter.
This research does not block the separately bounded success-path host join,
expand synchronous finalization into pending I/O, or change Core/Surface grammar,
ABI, the shared VC contracts or source lock. Both specifications remain compatible.
