# Measure the complete development command

This study timed a choice in the historical Python frontend. Each invocation
asked Core for the declarations of a provider (a library called by Surface).
The query could run a Lean script or start a compiled executable. How much
time did that choice save once the caller also had to lower the program and
compile a C object?

The current [driver](../../core/Vive/Surface/Driver.lean) still passes
`--core-query` to the host for `core-api`. A single `emit-core-export` goes
through the Lean frontend, whose [request](../../core/Vive/Surface/Driver/Options.lean)
omits the engine choice. Running this harness on current main can therefore
time the same export path under both labels. Use the measurement revision below
to reproduce the comparison. For a new performance question, start at the
[benchmark suite](../../benchmarks/README.md) and trace the command to the
implementation you intend to measure.

## Object-pipeline extension

At [`1f86e7db`](https://github.com/vive-code-lang/vive/tree/1f86e7db46e458ac0e641da3191b23d5f3d5f5b0),
switching to the compiled query roughly halved the median time to produce an
object after Core dependencies were built. The two clients exercised a scalar
call consuming words and a call that discarded an outcome while retaining
another owner. Each row starts a fresh process and includes the Lake dependency
refresh. Values are **interpreted → compiled** wall time.

| Timed command | Word client | Owner client |
| --- | ---: | ---: |
| Retrieve declarations with `core-api` | 507 → 228 ms | 527 → 230 ms |
| Check provider and emit Core with `emit-core-export` | 567 → 251 ms | 568 → 254 ms |
| Emit Core, check it, generate C and compile a Clang O2 object | 635 → 321 ms | 632 → 323 ms |

The pipeline clock stops at the object file, before linking. The runner used
one Linux CPU, twelve preflight jobs and eleven shuffled rounds of all twelve
treatments (132 samples). Core tools came from `11bdac21`, with identical
`core/` sources at the measurement revision. The runner compared declaration
replies, emitted Core, source maps and C. The two engine choices produced
objects of equal size for each client (1,080 and 1,128 bytes respectively).

Linux `wait4` reported a peak RSS for each stage. The median of the **largest
stage peak per pipeline** was 445–446 MiB interpreted and 96–97 MiB compiled
across the two clients. This statistic describes the compiler stages. For
first-build time and the size of the optional declaration executable, see
the [earlier query study](../authoring/declaration-query/README.md). It explains
the decision to keep interpreted queries as the default at that revision.

## Check the saved samples

From the repository root, use Git and Python 3 to verify the stage commands,
sample order and medians in the [original report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-query-object-timing.json).
A shallow checkout may need `git fetch origin 024f6d58d2060cc162b623c38ca296cfc50fe370`.

```sh
rev=024f6d58d2060cc162b623c38ca296cfc50fe370
git show "${rev}:docs/research/results/provider-query-object-timing.json" | python3 -c '
import json, sys
from surface.bench.evidence import validate
report = json.load(sys.stdin)
validate(report)
print(len(report["samples"]), "samples verified")
'
```

Expect `132 samples verified`. The [validator](evidence.py) recomputes the
summary from the captured observations. The original measurement revision
appears inside the report as `source_revision`.

## Repeat the historical experiment

Use a clean checkout of `1f86e7db46e458ac0e641da3191b23d5f3d5f5b0` on
Linux with Python 3.11+, Elan, Lean 4.19.0 and `clang-18` on the path. The
original run used Clang 18.1.8 on x86-64. Build the tools from that checkout,
then run the [pinned runner](https://github.com/vive-code-lang/vive/blob/1f86e7db46e458ac0e641da3191b23d5f3d5f5b0/surface/bench/provider_queries.py)
from its repository root on an idle machine.

```sh
lake=$(cd core && elan which lake)
(cd core && "$lake" build vive nativeC declarations)
run=$(mktemp -d)
python3 surface/bench/provider_queries.py \
  --lake "$lake" --core-tools-built-from HEAD --artifacts "$run/results"
```

The runner creates `$run/results` and writes `report.json` there. Success
prints six pairs of medians and sets the report status to `passed`. Keep the
new report with its actual revisions and tool versions using the
[evidence guide](../../docs/artifacts/README.md).
