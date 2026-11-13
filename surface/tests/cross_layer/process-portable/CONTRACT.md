# Portable owned-process cleanup

Issue [#325](https://github.com/vive-code-lang/vive/issues/325) concerns a race in
the Surface test transport. The background communication thread can reap a
leader just before the interrupted caller signals its numeric process group.
A race model can expose this ordering without deliberately recycling a PID.

This study exercises one alternative in isolation. The existing Linux helper,
its source-bound approval, and the generic transport have their own consumers.
Shahzad owns the decision to adopt a replacement. The first control is the
`portable.py` in the [November 7 macOS experiment](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/portable-process-325-macos-20261107.zip).

## Ownership

An isolated runner establishes a waitable child policy by setting its own
SIGCHLD disposition to SIG_DFL before creating threads. There is no concurrent
reaper or disposition change. Each leader starts a fresh session. Descendants
in the study stay in the leader's group. The caller sends cancellation to one
lifecycle owner. Only that owner can launch, signal or reap its leader. The
pipe workers own stdin, stdout and stderr respectively. A reaped leader, or a
poll whose outcome is unknown, closes the group-signalling path permanently.

Execution has three observable completion conditions: all three pipe operations
settle, the owner accounts for the leader, and the caller receives the original
result or interruption. On timeout or caller interruption, the caller gets every
captured output byte or decoded text chunk. If cleanup also fails, retain the
primary error and expose the cleanup failure. Treat an ordinary exit code as
the child's result. Arbitrary unkillable children, detached pipe holders,
foreign reapers and external disposition changes are outside this experiment.

## Observations fixed before execution

Use the [six unchanged cases](../process-smoke/CASES.json) and their original
child sources. Their platform-neutral input and stream expectations apply on
Linux and Darwin. The Linux-only subreaper receipt stays with its original
harness. Run the portable control in a fresh isolated process on each host.

| Case | Required observation |
|---|---|
| B01 | Binary stdin reaches EOF. Both output streams preserve all bytes, including NUL and invalid UTF-8. |
| T02 | Text input, empty EOF, decoded Unicode and newline translation match the frozen receipt. |
| E03 | Exit 65 retains both exact streams as an ordinary process result. |
| F04 | The registered live leader and pipe-holding descendant share the owned group. Timeout preserves both streams and the group is signalled before the leader is reaped. |
| F05 | The leader has exited and its descendant still holds the pipes. Observe an unreaped leader immediately before the group's one signal. |
| I06 | After the owned child's readiness and group identity are observed, signal only the isolated runner. Preserve the original interrupt and both streams. |

Independently exercise exceptional cleanup with simulated processes. Cancel
after the modeled reap but before poll returns and require zero group signals.
Inject a failure into the group signal, final wait and pipe cleanup separately.
For each, examine which error reaches the caller, whether earlier output is
available, which cleanup steps were attempted and whether a signal followed a
possible reap. The fakes must never target real PIDs. Retain initial failures.
Share the resulting contract and evidence before changing the generic runner.
