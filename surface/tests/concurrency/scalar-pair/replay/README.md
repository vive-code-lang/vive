# Replay the scoped scalar pair

From a Linux checkout with Python 3.10+, a C11 compiler, pthreads and the
toolchain pinned by `core/lean-toolchain`, run:

```sh
(cd core && lake build vive nativeC)
python3 surface/tests/concurrency/scalar-pair/replay/check.py synchronous
python3 surface/tests/concurrency/scalar-pair/replay/check.py candidate
python3 surface/tests/concurrency/scalar-pair/replay/check.py mixed
```

Use `--cc clang` or `--lake /path/to/lake` to select another installed
tool. The receiver uses a temporary build directory. The synchronous command
runs the arithmetic as ordinary calls. The candidate command compiles the frozen scoped programs
directly and propagates a frontend rejection.

The synchronous and candidate modes use the original [eight cases and launch-refusal control](../CASES.json)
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

The `mixed` mode runs one scalar and one Result-valued worker in each
orientation. Its [case table](../../result-workers/mixed/cases.json) gives the
expected outer Ok payload or `null` for a checked trap. A launch-refusal trial
reuses the ordinary successful inputs for each entry. The same native actor
checks public words, pointer sentinels on failure and the real pthread events.
[Mixed-width results](../../result-workers/STATUS.md)

## Worker entries on Linux

At [a711d22df](https://github.com/vive-code-lang/vive/commit/a711d22dfa80c4fba9df8a1eebadb9a9b84fb22a),
Clang 18 instrumentation observed the actual foreground function on the caller
and child function on its pthread. Each entered and returned once before join
completed in all 16 launched histories. Two kernel refusals and two raw input
refusals entered neither worker. Duplicating the foreground call preserved
the public words and pthread counts but doubled its observed entries. The 20
histories reuse the frozen cases in both call modes. [Evidence inventory](../../../../../docs/artifacts/inventories/surface-scalar-worker-events.json)

```sh
python3 scripts/artifacts.py restore surface-scalar-worker-events --from release
python3 .research-cache/evidence/pattern-in-scope/surface-scalar-worker-events-20261115/review_saved.py
```

## Relocated Linux SDK

A separate installed-client receiver built the frozen run on `a711d22df` as one export and as a group with a pure scalar sibling. Clang 18 and GCC 13 each built both SDKs. After moving the SDK, a fresh C11 client compiled against its installed public headers and `-lvive`. The client and SDK moved once more, then all four clients ran successfully from `/`. Each observed the same eight frozen scalar examples, and each group also checked the pure sibling on 63 and 64. On glibc 2.39 the DSO needed only `libc.so.6`; its real create and join imports required GLIBC_2.34. The DSO had no embedded runtime search path. [Installed-client evidence inventory](../../../../../docs/artifacts/inventories/surface-scalar-installed-sdk.json)

```sh
python3 scripts/artifacts.py restore surface-scalar-installed-sdk --from release
e=.research-cache/evidence/pattern-in-scope/surface-scalar-installed-sdk-20261115
cat "$e/receipt.json"
sh "$e/replay.sh" "$PWD"   # Linux, built nativeC, Clang 18 and GCC
```
