# Package admission and native rebuilds

The package loader shares declaration identities across the dependency graph. It sends Lean the interfaces and implementations needed for each package. The native builder tracks which bodies, calling conventions, effects and helper costs an object used. An edit that preserves those facts can leave the rest of the plan in place.

## Cold checking

The table shows medians from three fresh caches per compiler and graph. Each graph has 241 packages. Admission time starts after manifest resolution and includes counting imported units, checking and committing the cache. Memory is peak resident size for the driver and the largest individual compiler process, measured separately.

| Graph | Compiler | Imported units | Admission, s | Driver, MiB | Largest Lean process, MiB |
|---|---|---:|---:|---:|---:|
| Word chain | Before | 28,920 | 2.112 | 36.5 | 54.1 |
| | After | 240 | 0.300 | 36.5 | 52.2 |
| Logical diamonds | Before | 28,840 | 1.927 | 40.1 | 57.3 |
| | After | 320 | 0.394 | 39.6 | 54.2 |
| Private method choices in diamonds | Before | 28,840 | 34.171 | 45.9 | 74.1 |
| | After | 558 | 0.581 | 42.8 | 53.6 |

The biggest difference came from a graph with many implementations of one operation. Each package needs its own selection and dependencies. Other implementations used to be transferred along with every ancestor. Shared vocabulary, overlapping archives and compile-time execution can still require a larger environment. A changed private worker can invalidate safety admission even if its public signature is unchanged. [Warm and cold correctness checks](../../../core/tests/integration/packages/scoped_imports.py)

## Private edit with 96 exports

Each trial changed one constant, rebuilt a library and called every export. The table excludes the first cold build. It shows medians over 12 interleaved edits per compiler. Both compilers rendered and compiled one object in every edited build. The wall clock includes the driver, admission, planning, C compilation and linking. The result checks ran outside that clock.

| Graph | Plans before → after | Planning before → after, ms | Whole rebuild before → after, ms |
|---|---:|---:|---:|
| Call chain | 192 → 1 | 32.4 → 2.7 | 279 → 263 |
| Shared generic | 193 → 1 | 28.9 → 2.6 | 274 → 235 |

A change to the graph, object placement or shared bank requirements can still force a full plan. These clocks measure compiler work. The native return values passed, but the study does not time the compiled application.

## Reproduce

The runs used an Apple M5 Max, Apple Clang 21.0.0, Lean 4.19.0, Python 3.12.13 and a macOS deployment target of 14.0. The two revisions were [`a31446f263`](https://github.com/vive-code-lang/vive/commit/a31446f263) and [`38d3d4b066`](https://github.com/vive-code-lang/vive/commit/38d3d4b066). The old Python driver was instrumented to time the plan rebuild and count its recipes. The same compiler options and input programs were used in both arms. Cold cases ran in alternating order. All drivers exited 0.

Build `packageCore` in each checkout. Set `BEFORE` to the old checkout's `core` directory. From the current repository root, run the following commands.

```sh
study=benchmarks/studies/core/compiler_exports/package_graphs.py
for core in "$BEFORE" "$PWD/core"; do
  python3 "$study" word chain 241 --core "$core"
  python3 "$study" logical diamond 241 --core "$core"
  python3 "$study" policy diamond 241 --core "$core"
done
python3 "$study" native chain 96 --compare-core "$BEFORE"
python3 "$study" native fanout 96 --compare-core "$BEFORE"
```

To recover the old planning clock, start `time.perf_counter()` immediately before building the call index on a cache miss. Right after writing the plan reads, report elapsed time in `stats["plan_seconds"]` and the list of recipe symbols in `stats["planned"]`. Without this instrumentation the old driver still gives whole rebuild times and object counts.

## Saved inputs

The [private evidence archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/checked-composition-20261202.tar.gz) contains `package-samples.jsonl`, the eight initial patches from the [matched authoring study](../2026-12-02-kv-authoring/README.md), and the three original compiler rejections. Patch names identify language, seed and number of authors. Each replay uses a fresh service tree and cache. It runs the native oracle without asking a model.

```sh
python3 scripts/artifacts.py restore checked-composition --from release
samples="$PWD/benchmarks/results/2026-12-02-checked-composition"
for language in vive rust; do
  ./benchmarks/bench study kv-authoring -- --out "/tmp/kv-$language-replay" \
    --fixture-revision 43619de1821532227437ddfd2c138bff009695a2 \
    --replay "$language" "$samples"/"$language"-*.patch
done
```
