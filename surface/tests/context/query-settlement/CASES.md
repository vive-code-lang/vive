# Direct query settlement after worker cancellation

This Linux mechanism experiment concerns one unprivileged native leaf behind a separately sessioned metadata-query launcher. The worker's one lifetime-governing thread creates it. No descendant, credential transition or access to external process IDs is in the claim.

The creator supplies its own PID before spawn. Its child sets the Linux parent-death signal to SIGKILL and compares the observed parent *after* arming and before exec. A supervisor outside the worker session adopts descendants. A private Unix socket receives the launcher's pidfd opened by the launcher for itself, using kernel credentials to identify the sender. Separate pidfds and waits identify the worker and leaf even across reparenting. Final waits settle both. Each test process has an independent alarm fallback. Deadlines select a failure or fail the trial; they never stand in for observed readiness or exit.

The direct-exec probe reports its received parent-death signal at entry. Its input is a sealed executable memfd and its stdout and stderr are independently retained. Signals target kernel pidfds. Timeout and interruption are distinct original causes. The unarmed control is kept live by a protocol read and responds to a post-parent-death challenge before it exits voluntarily.

| Case | Ordered readiness and trigger | Worker | Leaf | Complete leaf stdout | Complete leaf stderr |
| --- | --- | ---: | ---: | --- | --- |
| normal | observes both-ends-ready then permits ordinary success | 0 | 0 | result=42 LF | query: begin LF |
| timeout | readiness → an actual expired wait for the still-blocked worker → kill worker | SIGKILL | SIGKILL | partial LF | query: begin LF |
| interruption | readiness → targeted SIGINT while the owning controller waits → retain KeyboardInterrupt → kill worker | SIGKILL | SIGKILL | partial LF | query: begin LF |
| wrong-parent | use a deliberately impossible expected parent; verify wrapper exits before exec | 0 | 75 | empty | query: parent changed LF |
| death-before-arm | wrapper waits at pre-arm control point; kill and wait for worker; release wrapper | SIGKILL | 75 | empty | query: parent changed LF |
| unarmed neighbor | exec same memfd without arming; check signal zero, kill and wait for worker, challenge leaf | SIGKILL | 0 | partial LF orphan acknowledged LF | query: begin LF |

Normal, timeout and interruption require the memfd probe to report KILL; the unarmed neighbor must report zero. Wrong-parent and forced pre-arm death must emit no exec-ready event. The exact source, forecasts, artifacts, return code and first failure must be retained. This mechanism gate precedes a distinct known-provider adapter gate with a newly selected source/capture. Neither gate changes historical admissions or establishes whole-tree containment.
