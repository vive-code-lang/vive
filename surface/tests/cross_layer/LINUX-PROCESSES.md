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
tests establish the modeled ordering; real owned-process smoke tests and an exact
new helper selection are still required before A's runtime gate. This changes no
language syntax, admission rule, Core ABI or paired specification contract.
