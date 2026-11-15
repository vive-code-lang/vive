# Measure the complete development command

Run `provider_queries.py` on Linux with prepared Core tools. Supply the Git
revision those tools were built from; the runner checks that provenance before
measuring. The command below writes disposable output under `/tmp`.

This extends the earlier [declaration-query workflow study](../authoring/declaration-query/README.md),
which already measured a warm win, a much slower first compiled build and a
large optional development executable. Retain that study's interpreted-default
decision. The new contribution is matched scalar/resource clients and the
complete native object pipeline, not rediscovery of the warm-query tradeoff.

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
  --artifacts /tmp/vive-provider-query-timing
```

## Object-pipeline extension

The run at `1f86e7db` retains 132 measured samples after twelve preflight jobs,
using eleven balanced randomized rounds on one allowed CPU. Actual Core tools
were built at `11bdac21`; their Core source is unchanged at the measurement pin.
[Raw samples and commands](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-query-object-timing.json)
are validated by `evidence.py`, including complete stage inventories and
recomputed medians. Failed setup attempts are not included as successful samples.

| Warm command median | Words: interpreted / compiled | Owners: interpreted / compiled |
| --- | ---: | ---: |
| Public query | 507 / 228 ms | 527 / 230 ms |
| Surface export | 567 / 251 ms | 568 / 254 ms |
| Complete object pipeline | 635 / 321 ms | 632 / 323 ms |

Both engines return the same declarations and byte-identical Core, source maps
and C. Object sizes are unchanged (1,080 bytes for words; 1,128 for owners).
Median maximum stage RSS is about 445–446 MiB interpreted versus 96–97 MiB
compiled for these pipelines. This is the reported maximum stage value, not
simultaneous process-tree memory or application RSS.

The approximately 1.96–1.98x warm pipeline speed agrees with the earlier query
study; its much larger first compiled build and development executable remain
real costs. Keep interpreted queries as the default and use the existing
`--core-query compiled` option deliberately for prepared development workflows.
This is neither a token-efficiency result nor a change to deployed binaries.
