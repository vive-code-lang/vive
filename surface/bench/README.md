# Measure the complete development command

`provider_queries.py` compares the existing interpreted and compiled declaration
engines on two independently exercised clients: consumed scalar calls and an
ignored retained-owner outcome with an older live owner. It changes no language
rule, normal emitter option, query schema or engine default.

Each engine must freshly ask Core to check the same provider. Preserve the
existing Lake dependency refresh and cross-process lock; a cached declaration
or stale binary is not an acceptable timing shortcut. Before measuring, require
identical public declaration replies, emitted Core/source maps and generated C
for both engines. The separate literal behavior receivers remain the correctness
evidence; matching outputs alone are not independent semantics.

Measure three treatments for both clients:

1. Public `core-api` retrieval, including Python, Lake refresh and query startup.
2. Public `emit-core-export`, including fresh provider checking and Surface work.
3. That export followed by actual Core admission, native C emission and Clang O2
   object compilation. This is an object pipeline, not a linked application.

Use warm dependencies, fresh processes, one allowed CPU, balanced randomized
orders and repeated trials. Retain individual wall/child-CPU observations and
Linux `wait4`'s reported peak RSS for each command. The pipeline's maximum reported
stage RSS is not simultaneous whole-tree memory. Include refresh costs instead
of timing only an already-running query executable. Keep tool versions, source
revision, commands, sizes, ordering seed and all samples. Do not run unrelated
repository builds/tests during the measurement.

This screen does **not** measure a clean Lean/toolchain build, cold filesystem
cache, agent task success, runtime throughput or full deployment. In particular,
compiled queries may cost substantially more on first build. A faster warm result
can justify investigating an engine choice when a compiled tool already exists;
it cannot justify silently using stale tools, removing refreshes or claiming a
cold-build win. Preserve an explicit interpreted path and useful build failures.

The Linux runner captures each spawned command's usage directly through `wait4`,
without an extra timing process or a cumulative-child RSS reading. It requests
source maps explicitly and records the actual Core executable build revision;
an older build is allowed only when its `core/` source is unchanged in Git.

Run after the pinned Core dependencies are available:

```sh
.venv/bin/python surface/bench/provider_queries.py \
  --lake /path/to/core/lake --core-tools-built-from REV \
  --artifacts .local/provider-query-timing
```
