# Linux-owned qualification processes

`linux_processes.run_process` keeps exit observation, group signalling and reaping
with one caller. Pipe workers only feed stdin and drain stdout/stderr. Linux
`waitid(WNOWAIT)` observes exit while retaining the leader's identity through any
group cleanup. After final reaping begins, no further group signal is allowed.

This is a separate Linux helper for new bounded qualifications. It requires
`waitid`/`WNOWAIT` and default `SIGCHLD` before launch. The caller must ensure no
external child reaper, concurrent signal-disposition change or detached descendant
holding its pipes. Unkillable kernel IO is outside its deadline guarantee. It
returns ordinary `CompletedProcess` data, preserves binary bytes or normal text
translation, and attaches drained diagnostics to timeout/interruption errors.

The generic `processes.py` and historical runs remain unchanged. Its background
`communicate` can reap a leader before the main timeout handler signals the old
group ID; [#325](https://github.com/vive-code-lang/vive/issues/325) tracks that
source-level race and the unfinished portable replacement. A return-code check
alone cannot synchronize against a background reaper. No actual PID-reuse incident
or signal to an unrelated process was observed in this work.

The twelve deterministic fake-process tests cover binary/text input and output,
EOF/BrokenPipe, timeout/interruption, exit/drain order, final-wait interruption,
foreign reaping, nonzero status and prelaunch platform gates. They launch no real
process, signal or thread:

```sh
.venv/bin/python -I -B surface/tests/test_linux_processes.py
.venv/bin/python -I -O -B surface/tests/test_linux_processes.py
```

Unittest discovery installs neither an audit hook nor a global bytecode setting.
The standalone qualification rejects skipped/incomplete methods. Fake transport
tests establish the modeled ordering. The separately frozen
[six real smoke controls](process-smoke/README.md) now pass at producing
`2c479b430`, including the outer supervisor and Root's saved inspection.
The [approval](process-smoke/approval.json) records six direct leaders, two adopted
descendants, three group kills, the own-runner interrupt and complete streams.
All 59 release members restore exactly and pass saved inspection; this is one
normal-Python OS run, separate from optimized pure checks. A's runtime gate
remains unrun. This changes no
language syntax, admission rule, Core ABI or paired specification contract.

The closed environment also requires `SA_NOCLDWAIT` to be clear. Python's
`getsignal` check observes the handler, not every `sigaction` flag; this helper
does not independently enforce that ambient precondition. Linux documents
nonignored `SIGCHLD`, no `SA_NOCLDWAIT` and no other reaper as the conditions
preserving a terminated child's unrecycled PID. [Linux process identity](https://man7.org/linux/man-pages/man2/pidfd_open.2.html)
and [non-reaping wait](https://man7.org/linux/man-pages/man2/waitpid.2.html).

Python documents that `communicate` waits for termination as well as draining
pipes, which is why moving it to a reader thread also moves reaping there.
Its `os.waitid` interface is unavailable on macOS; the new helper's Linux
capability gate preserves that explicit host boundary. [Subprocess API](https://docs.python.org/3.12/library/subprocess.html#subprocess.Popen.communicate),
[waitid availability](https://docs.python.org/3.12/library/os.html#os.waitid).
