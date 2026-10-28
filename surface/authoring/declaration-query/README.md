# Faster repeated interface queries, with a cold cost

Core's optional compiled declaration executable reduces this six-command Surface
workflow from a median **2.824 s to 1.336 s** after preparation. Its paired time
ratio is 0.475: about 2.11x workflow speed, **not token efficiency**. Starting
with empty Lake build caches reverses the result: **29.624 s interpreted versus
136.476 s compiled**. The executable alone is 145,340,560 bytes on this host.

The [protocol](PROTOCOL.md) was frozen at `b931107c`; the completed run used
`044b8d1c`, Python 3.12.7, Lean 4.19.0 and the existing development machine.
[Retained observations](../../../docs/spec/results/surface-declaration-workflow.json)
include every command, output, query stage, usage cell and failed initial attempt.
[The writer](retain.py) only normalizes private paths and pools repeated text;
expansion reproduces the normalized record exactly. This is not another run.

| Condition | Interpreted | Compiled |
| --- | ---: | ---: |
| Six-command workflow, warm median | 2.824 s | 1.336 s |
| Empty build-cache workflow, one sample | 29.624 s | 136.476 s |
| Resulting cold build-cache logical bytes | 33,460,250 | 183,523,647 |
| Optional declaration executable | absent | 145,340,560 bytes |

Eight warm pairs alternate treatment order; every compiled/interpreted ratio
lies between 0.462 and 0.499. The installed toolchain and OS page cache are shared;
the cold samples clear neither. On the existing compiler development cache, the
first compiled workflow takes 2.722 s. That prepared machine already has native
dependencies and does not represent a fresh checkout. Logical file sizes are
not compressed package size or an installed application footprint.

## What ran

Each workflow launches the actual Surface CLI six times: public and lexical
Core projections, Surface check, Surface API, inline export and shared export.
Both treatments refresh dependencies and hold the existing lock across refresh
and reading. The experimental child substitutes only the build/query commands;
it retains the production parser, binder, emitter and validation.

All six outputs and both emitted Core files match exactly across the treatments.
Twelve untimed query controls verify public/private scope, a promoted declaration
on the next read, and rejection after an invalid edit. These tests establish no
new native behavior; the unchanged vector programs retain their own execution
evidence. The first attempt failed before a compiler invocation because this
host lacks `/usr/bin/time`. The completed driver uses Python's `getrusage` in
each fresh CLI process instead. Reported RSS is the largest process high-water
mark, not simultaneous process-tree memory.

## Decision and reproduction

The production `--core-query compiled` option is implemented at `0a24f76e`.
The public CLI replay at `818170ae` reproduces all six responses and both Core
exports against the preimplementation record, with the default and compiled
paths. [Verification record](../../../docs/spec/results/surface-declaration-option.json)
and [replay](verify.py). The existing independent interface corpus also passes
with compiled queries: four original views, two later holdouts, four refusals
and four corrupt-data controls. Mixed-engine locking and failed-build tests
retain the same refresh boundary.

Keep the interpreted path as the default. The warm improvement warrants an
explicit compiled opt-in for repeated development queries, with its first-build
and disk costs visible. Neither path may skip refresh or silently use stale
facts. This experiment changes no language contract, API projection, ownership
guarantee or native output. Paired D37/C36 therefore needs no semantic revision.

The initial experiment requires a development cache without an existing
`declarations` executable, and writes fresh ignored artifact directories:

```sh
python3 surface/authoring/declaration-query/measure.py \
  --lake /path/to/pinned/lake --artifacts .local/declaration-query/new-run \
  --report .local/declaration-query/new-run.json
```

Do not remove an actively used compiler cache to satisfy that condition. Use an
isolated checkout. No other timing job or compiler build ran in this checkout
during the measurement. Broader workloads, other machines, actual agent tokens
and application performance remain separate measurements.
