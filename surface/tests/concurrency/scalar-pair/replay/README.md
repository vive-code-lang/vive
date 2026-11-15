# Replay the scoped scalar pair

From a Linux checkout with Python 3.10+, a C11 compiler, pthreads and the
toolchain pinned by `core/lean-toolchain`, run:

```sh
(cd core && lake build vive nativeC)
python3 surface/tests/concurrency/scalar-pair/replay/check.py synchronous
python3 surface/tests/concurrency/scalar-pair/replay/check.py candidate
```

Use `--cc clang` or `--lake /path/to/lake` to select another installed
tool. The receiver uses a temporary build directory. The synchronous command
runs on current Core and Surface. The candidate command compiles the frozen
scoped programs directly and exits nonzero if the frontend rejects them.

Both modes use the original [eight cases and launch-refusal control](../CASES.json)
and [ordered holdout](../ORDERED.json). Each program passes through the
inline and shared call pipelines. Core Reference checks the status, output
words and held elements. Linux clients exercise the pointer export with
sentinels and the generated value-returning header against the shipped shared
library. A passing run reports 18 Reference observations and 40 native calls.

The synchronous client keeps its ordinary result when Linux disallows new
threads. The scoped client must attempt one real `pthread_create`, receive
`EAGAIN`, return `Err(0)` and leave the start/entry/return/join counts at
zero. The raw input refusal must precede any launch. Admitted work enters
and returns from the pthread trampoline once and joins before the host
returns. The counters observe the pthread boundary. Independent foreground
call counts and the order of pure source computations require separate
instrumentation.

The [Linux actor](../../../../../core/bench/concurrency/linux_launch_actor.h)
also works with other exported signatures. Compile its adjacent `.c` into
the host with `-pthread -Wl,--export-dynamic -ldl`. Call
`launch_actor_begin(refuse)` in a fresh process, invoke the public export,
then read `launch_actor_read()`. Only the short-lived refusal process
changes its own soft thread limit and, if root, switches to `nobody`.
