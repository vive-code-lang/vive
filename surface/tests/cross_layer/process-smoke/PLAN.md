# Linux process helper: six finite OS smokes — SOURCE/DATA ONLY

Unrun, before any smoke-driver authoring. Root reviews/freezes these child bytes,
CASES.json, identity/cleanup/deadline contract and exact helper/interpreter source
selections first. No child/helper/Source/compiler/Core import or execution, build,
query, real process/signal/thread or model request prepared these answers.
The generic ce8 helper/runs remain unchanged; issue325 stays open.

## Scope and counts

One isolated, Root-owned standalone smoke runner on Linux, normal Python. Six
ordered run_process calls: binary, text/EOF, ordinary65, live fork timeout,
exited leader/held pipes timeout, self-SIGINT. They launch six owned leaders and
two fork descendants: eight controlled child identities, plus the runner itself.
No actual-O repeat is selected; the fake12-method normal/-O results are separate.
Expect three SIGKILL group calls (two timeouts and interruption), one SIGINT to
the runner's OWN captured PID, six direct-child reaps and two adopted-descendant
reaps. Counts of waitid polls/IO reads are variable and are not observations or
performance results. No real PID reuse is induced or claimed.

Selected helper is unchangedac4b2db41d7bb290bc9c78144357560458f64e59; maintained
fake receiver0edde332352b6684b49ec42e7824dbaf65f0e817. Root selects their actual
published Git/path objects, Python executable+stdlib/runtime, future runner and
canonical fresh task directory explicitly before launch. This packet creates no
approval, fake future hash or fallback to generic processes.py.

Use actual selected Python -I -B -S CHILD [fixed case arguments], bound to each
exact child file in MANIFEST.json. Root records full actual argv/env/cwd/streams,
helper source, interpreter and run root before the first call. Parent locale is
explicit UTF-8 (C.UTF-8); text decoding/translation is the declared API behavior.
No tool/network/config/environment discovery or project-language target occurs.

## Literal streams and finite children

CASES.json specifies exact input type/value, complete stdout/stderr and completed
status or exception type. Binary values use hex as a lossless DATA representation.
Text case uses stdin=None and its fixed Unicode output occurs only after reading
stdin to EOF, so it checks the empty-stdin close as well as universal newlines.
Binary case separately sends non-UTF8/NUL/CRLF input and receives it unchanged.
Text expected raw child bytes are source literals, not independently observed raw
wire: actual text API results have declared newline translation. Retain exact
typed returned strings and their separately labeled UTF-8 storage.

All five child files explicitly set/unblock default SIGALRM and arm8 seconds;
fork descendants rearm8 seconds. The two fork modes share one exact program.
Ordinary children terminate immediately once stdin EOF arrives. Long-lived
branches sleep only8 seconds; no SIGINT is sent by child programs. This is a
bounded ordinary-Linux fallback, not a hard deadline against uninterruptible IO
or an unscheduled process. No timing sample establishes a speed guarantee.

Timeouts are3s for binary/text/status65,1s for both fork cases and4s for SIGINT;
Root's OUTER ownership deadline is75s for the whole runner. No silent retry or
skip: slow startup/missing readiness/wrong phase is a retained smoke failure,
not a product-semantic conclusion or an excuse to learn another expected stream.

F04/F05 require fresh exclusive0600 leader.json/descendant.json/descendant-ready.
PID/PPID/PGRP values are UNKNOWN until that actual run; compare them with the
actual Popen object and kernel ownership, never replace an expected PID with an
observed untrusted value. The marker follows the complete descendant stderr
write. Parent emits its one stdout marker only after descendant readiness.
F04 leader stays live; F05 exits0 while descendant still holds both output pipes.
Require a real non-reaping WNOWAIT observation of the exited F05 leader before
timeout (see witness boundary below), then full captured markers/TimeoutExpired.
This establishes the finite reached interleaving, not arbitrary race safety.

## SIGINT target and bounded coordination

For I06 only, the runner uses default SIGINT handling and unblocks SIGINT in
its OWN process before the call. A single owned signaller thread waits for the
fresh interrupt-ready file and exact fresh leader.json/Popen identity. It sends
os.kill(captured_runner_pid, SIGINT) ONCE, never killpg/SIGINT, never a child PID,
Root's parent PID or a PID supplied by a file/request. Source child is still in
its8s live wait; signaller readiness deadline1s is earlier than helper4s.
Require actual delivery before helper completion and preserve KeyboardInterrupt
with full binary stdout/stderr; otherwise fail the smoke. Caller cancellation
and thread join must prevent an abandoned late signal. Root reviews that small
runner coordination before implementation; no timing-based safety proof follows.

## Owned descendant cleanup and witness boundary

Propose an explicitly owned Linux subreaper RUNNER (PR_SET_CHILD_SUBREAPER,
verified by PR_GET_CHILD_SUBREAPER, source constants reviewed from Linux headers).
This setting affects only the new runner. It must install NO SIGCHLD handler or
background/global reaper. Helper alone observes/reaps its exact direct child.
Only AFTER each helper call returns/raises may the runner waitpid the one exact
known adopted descendant. Validate PPID/owned membership before that wait and
retain actual signaled status; never waitpid(-1). F04/F05 expect descendant
SIGKILL. This avoids pretending orphan PID disappearance is guaranteed under an
unknown init/reaper. If Root declines this mechanism, revise/freeze cleanup
before code; do not silently accept unreaped descendants or invent absence.

Retain direct Popen ownership/PID/group association, original child metadata and
actual direct/adopted wait statuses. A narrow trusted read-through wrapper may
record actual Popen, waitid results and group-signal calls without changing return
values, reaping, steering the child or replacing helper behavior. F05 must record
one non-null WNOWAIT result for its exact still-unreaped leader. Instrumentation
source/identity and its no-reap/no-steering role need Root review BEFORE the
driver is frozen. No independent PID telemetry is claimed until implemented.

On failure the outer owner preserves first error/full streams, stops further
cases, and retires only its exact owned processes. It must not signal a reaped
PID/group; use the same reviewed ownership/pin rules or wait for the finite child
fallback before reporting any unresolved custody. Preserve unknown cases for
Root, never broad-pkill. Successful completion requires all eight controlled
children reaped, no live selected child, no pending self-signaller, and no
unresolved cleanup. No installed Python/tool/cache/source file is deleted.

## Interpretation and next action

This packet is manual source/data. AST parsing/byte hashes do not execute children
or demonstrate kernel behavior. Future six successful smokes would be finite OS
evidence for these selected paths, not deterministic interleaving/PID reuse proof,
portable-helper repair, native correctness, a language/runtime theorem or cost/
performance result. Fake tests provide the deterministic lifecycle regressions.
Root must approve the subreaper/witness/self-signal details, actual runner source,
outer cleanup and external inputs, then freeze its actor plan before execution.
No smoke driver exists here. Future authored promotion uses Conventional Commits,
e.g. test(surface): freeze Linux process smoke controls.

## Signal-initialization addendum before maintained freeze

[SIGNAL-INITIALIZATION.md](SIGNAL-INITIALIZATION.md) and its JSON/source pins
add an explicit no-SA_NOCLDWAIT ambient precondition. The owned standalone
runner must initialize SIGCHLD to SIG_DFL in its main thread before any threads
or Popen, even if getsignal already reports default, and abort on reset failure.
The reset relies on reviewed CPythonv3.12.7 HAVE_SIGACTION behavior and trusted
installed-interpreter/Linux correspondence; getsignal alone does not inspect
action flags. No foreign/background reaper or later SIGCHLD mutation is allowed.
This clarifies initialization only: children, six cases, streams, counts and
deadlines remain byte-identical to the initial packet. No unsafe sigaction
struct ABI inspection, new helper behavior, driver or execution is introduced.
