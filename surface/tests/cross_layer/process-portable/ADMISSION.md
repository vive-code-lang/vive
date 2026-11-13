# Waitable children in an isolated supervisor

The caller's SIGCHLD policy determines whether it can reap its own children.
An opt-in external supervisor can initialize its own process-wide disposition
before it creates threads or children. The caller sends cancellation over a
pipe and receives an explicit result frame. This is an experiment for #325.

| Initial policy | Caller waiting for its own exit-33 witness | Supervisor after local initialization |
|---|---|---|
| Default SIGCHLD | Exit 33 | Two non-consuming observations of exit 42, followed by an exact wait |
| Explicitly ignored SIGCHLD | ECHILD | Same |
| Default handler with SA_NOCLDWAIT | ECHILD | Same |
| Auto-reap injected inside supervisor before setup, caller default | Exit 33 | The reset visibly clears SA_NOCLDWAIT and the two observations agree |

Each row ran once for ordinary completion and once for cancellation on both
Darwin arm64 and Linux x86-64, under ordinary and optimized Python. On
completion the target returned status 19, stdout `wire` and stderr `note`.
After target readiness the explicit cancel message caused a KeyboardInterrupt
with both streams and one owned group signal before the final wait. The
caller's raw SIGCHLD disposition matched its own pre-run state in every case.

A C test witness used each host's installed headers for `sigaction` and
`waitid`. The initial cross-exec observations showed that default-handler
SA_NOCLDWAIT was already clear at supervisor entry on these hosts. The added
supervisor-local injection tests the reset itself. On Darwin an explicitly
ignored SIGCHLD also set SA_NOCLDWAIT. The saved reader checks the effective
caller wait result and preserved flags for that policy.

This boundary assumes one owner of target waits, stable supervisor policy, a
live caller and working cancellation/result pipes. With automatic reaping in
the caller, the parent's subprocess return code alone cannot authenticate worker
completion. A complete explicit result frame supplies the observed outcome.
Loss of the caller, protocol truncation and detached descendants require their
own decisions before changing the shared transport.

The [isolated admission packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/portable-process-admission-20261113.tar.gz)
contains the supervisor, OS witness, initial runs and additive reset controls.
Inspect it independently with

```sh
python3 scripts/artifacts.py restore portable-process-admission --from release
root=.research-cache/evidence/pattern-in-scope/portable-process-admission-20261113
python3 -O "$root/review_saved.py" "$root"
```
