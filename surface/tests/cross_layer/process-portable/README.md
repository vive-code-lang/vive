# Portable process cleanup qualification

The [frozen contract](CONTRACT.md) at `9d04809c5` exercises the original
portable prototype and a revised cleanup path in isolated runners. Both
executed the same six previously frozen child programs under ordinary and
optimized Python on Darwin arm64 and Linux x86-64. The public generic helper
and the independently qualified Linux helper have separate adoption histories.

| Host | Python | Original candidate | Revised candidate |
|---|---|---:|---:|
| Darwin 25.6, M5 Max | CPython 3.12.13 | 6 ordinary + 6 optimized | 6 ordinary + 6 optimized |
| Linux 6.2, Xeon | CPython 3.12.3 | 6 ordinary + 6 optimized | 6 ordinary + 6 optimized |

Each run checked the frozen status and complete byte or text streams, the
owned leader's identity and its final reap. Group signals targeted the group
created by the registered child. Both hosts exposed an exited zombie leader
while its live descendant held the pipes. Linux also reaped both adopted
descendants after SIGKILL in every six-case run.

Two initial Darwin receiver attempts stopped at the exited-leader case.
Darwin's `getpgid` on that zombie returned `ESRCH`, although `ps` showed
`Z`. Linux returned the leader's group ID. The revised observer verifies
the session/group identity from the registered leader, the child's own
metadata, and the live descendant's group. It records the exited-leader
query as a platform observation. The early partial reports are retained.

## Failures after cancellation

Five separately controlled paths expose the difference in error handling.
All use modeled child PIDs. The interrupt case delivers SIGINT only to the
isolated test runner.

| Injected event | Original prototype | Revised candidate |
|---|---|---|
| Group signal fails after the deadline | Signal error replaces the timeout, final wait is skipped, both captured streams are lost | Timeout retains both streams and the signal error, and final wait is attempted |
| Final wait fails | Wait error replaces the timeout and diagnostics | Timeout retains both streams and the wait error |
| Pipe close fails during cleanup of a feeder failure | The close error replaces the feeder failure | The feeder failure remains primary and carries the close error and streams |
| Caller interrupt, then group signal and wait fail | Caller receives the interrupt with empty streams and zero cleanup errors | Caller receives the interrupt, both streams and both cleanup errors in order |
| Cancellation between modeled reap and poll publication | Zero group signals | Zero group signals |

The revised candidate gives a single lifecycle owner authority to signal and
reap. It attempts the remaining cleanup steps after a failure, then returns
the primary exception with its collected streams and secondary failures.
A failed final wait is recorded as an attempted wait. Real inability to
terminate a group can still prevent its pipe workers from finishing. The
finite runs assume waitable children, stable SIGCHLD handling, no external
reaper and no detached process holding the pipes. A separate review is
needed before adopting a helper with these assumptions in a shared Python
process. Issue [#325](https://github.com/vive-code-lang/vive/issues/325)
tracks that decision.

## Replay

The [portable cleanup packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/portable-process-cleanup-20261113.tar.gz)
contains the two candidate sources, original child fixtures, receiver, fault
injections, and raw observations. The [earlier macOS control](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/portable-process-325-macos-20261107.zip)
and the separately retained Linux smoke keep their original source and results.

```sh
python3 scripts/artifacts.py restore portable-process-cleanup --from release
root=.research-cache/evidence/pattern-in-scope/portable-process-cleanup-20261113
python3 -O "$root/review_saved.py" "$root"
```

From the restored packet, use `python3 -I -B -S study.py revised/portable.py OUT`
with a new scratch output directory to replay the real children. Run
`faults.py` and `interrupt_cleanup.py` with the same candidate and an output
JSON path to replay the modeled failures. Each tool runs in its own process.

## Failure of the diagnostic callback

Shahzad supplied two additional counterexamples after reviewing the first
candidate. Throwing from the signal or wait event recorder masked the timeout,
lost the captured streams, and skipped the final wait. In the latter case the
group had already been signalled. Both counterexamples reproduced with his
unchanged fake-only detector.

The additive candidate records the first observer failure and retires that
observer. The lifecycle owner still polls, signals when eligible, waits and
settles the pipes. On natural exit, an observer failure reaches the caller
after the child has been accounted for. When a deadline expires, the timeout
carries the captured streams and the observer failure as a secondary error.
Seven fake-only paths exercise failure at launch, poll, reap, signal and wait.
All passed under ordinary and optimized Python on both hosts, including zero
signals after natural reap. Both hosts also repeated the six real child cases
and the previous cleanup and interruption controls.

The [observer-failure packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/portable-process-observer-20261113.tar.gz)
contains the peer detector, its original counterexamples, the additive candidate
and the new receipts. The first packet supplies the original six-case receiver
and fixtures. Restore both groups for comparison.

```sh
python3 scripts/artifacts.py restore portable-process-cleanup portable-process-observer --from release
base=.research-cache/evidence/pattern-in-scope
python3 -O "$base/portable-process-observer-20261113/review_saved.py" \
  "$base/portable-process-observer-20261113" "$base/portable-process-cleanup-20261113"
```

The [isolated-supervisor admission study](ADMISSION.md) checks whether a
dedicated process can own child waits while preserving the caller's SIGCHLD
policy. It covers natural completion and explicit cancellation on both hosts.
