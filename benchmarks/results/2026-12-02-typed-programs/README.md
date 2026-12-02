# Typed programs on M5 Max and Xeon

All 33 procedures in the durable key-value server and the 10 Benchmarks Game
entry points satisfy their authored Surface contracts in the checked Core
graph. The separate execution proofs cover fewer procedures. A one-file
server edit still rebuilds one object. The task queue benefits some workloads
and slows others.

## What was proved

The [typing checker](../../../core/design/explicit-typing.md) decides the rules for
an explicitly annotated graph. We ran the `--typing` query over the
declarations in every tracked Vive file and package manifest. All 5,363
standalone inputs with admitted bodies earned the certificate. Of the other
1,448 files, 37 contained no bodies and 1,411 did not admit in isolation.
These include rejection fixtures and files that need a package context.
Of 30 manifests, 27 certified and three had no bodies. Ten needed the
generated source or compiled dependencies provided by their tests.

A second query selected each concrete entry, including private recursive
workers. Both machines returned the same counts.

| Program | Entries | Core typing and authored exit contract | Source evaluation and ownership in Reference | Selected link |
| --- | ---: | ---: | ---: | ---: |
| KV wire | 10 | 10 | 10 | 10 |
| KV index | 4 | 4 | 0 | 1 |
| KV journal | 9 | 9 | 2 | 2 |
| KV service | 10 | 10 | 0 | 0 |
| Benchmarks Game | 10 | 10 | 0 | 0 |

The two journal helpers are `acknowledge` and `missing`. The
[coverage guide](../../../core/design/checked-declarations.md#check-proof-coverage)
lists the assumptions behind each certificate.
For example, `./dev coverage examples/durable-kv/journal acknowledge`
checks consumption of the receipt. Proving a return in the typed graph
does not prove that the code generating the receipt synced the right
bytes to disk. The OS adapter and filesystem remain trusted.

The declaration sweep alone missed two defects. Specialization could
allocate a second set of slots for an already opened record. Selecting
a private recursive worker could also send its internal name back through
the source parser. The concrete queries exposed both. The checker now
reuses the places and resolved call targets.

## Verification

The following runs exited 0 on the final compiler.

| Check | M5 Max | Xeon |
| --- | --- | --- |
| Lean build, `Audit.lean`, service and interleaving examples | 12,890 public theorems audited | Same |
| Core regression clients | 71 | 71 |
| CPU conformance, draft 343 / contract 355 | 32 | 32 |
| Surface tests | 3,162 discovered, 39 Linux cases skipped | 44 focused cases, including the 39 |
| Optimizer replay, reduction and emitted C | Passed | Covered by the relevant Core clients only |
| Paired spec conformance and reader | 270 fixtures, 23 oracle inputs, 58 native storage programs, 4 Rust host inputs. Chromium 153 passed 16 layout and theme combinations. | CPU conformance only |

The audit found only `propext`, `Quot.sound` and `Classical.choice`.
The M5 task suite also passed AddressSanitizer with UBSan and a
separate ThreadSanitizer run after changing publication. On Linux the
unsigned-overflow debugger fixture linked the system UBSan runtime because
the installed Clang lacked its runtime archive. The timed binaries used
plain Clang. One Linux conformance connection dropped before completion.
Rerunning with an on-host receipt completed all cases.

## Compiler and application builds

Each host ran six alternating pairs with a fresh package cache for each
revision. Each arm then repeated the unchanged build and edited the
server’s polling interval. The table gives earlier → revised medians.
Build times include package checking, code generation, Clang and linking.
RSS is the peak for the largest individual process reported by `wait4`.

| Durable KV | Apple M5 Max, Apple Clang 21 | Xeon Platinum 8573C, Clang 18.1.3 |
| --- | ---: | ---: |
| Clean build, ms | 1,538 → 1,534 | 2,184 → 2,305 |
| Unchanged build, ms | 77 → 78 | 122 → 124 |
| Server edit, ms | 539 → 546 | 900 → 932 |
| Clean peak RSS, MiB | 117 → 133 | 141 → 148 |
| Executable, bytes | 79,320 → 79,624 | 59,856 → 64,192 |

On both hosts the clean build checked 458 → 465 procedures and compiled
30 → 32 objects. The unchanged build checked and compiled none. Editing
the server rechecked one procedure and compiled one object in each arm.
The larger application and changed compiler both contribute to these times.

To separate compiler cost, we exported identical inputs to C in 32
balanced pairs after warm-up. The clock includes process launch, loading,
checking, optimization and rendering. It excludes Clang and proof queries.
The median paired time ratios for PCM, acyclic code, wide fields, planar
conversion and many loops ranged from 0.986 to 1.013 on M5 and 0.982 to
1.020 on Xeon. Only planar conversion on M5 had a 95% sign-test interval
wholly above 1.00 (1.002–1.018). In the earlier run the same case was
1.019 on Xeon (1.008–1.031). This small set does not establish a general
compiler speedup or no overhead.

## Native execution

Each [durable KV](../../studies/durable_kv/README.md) binary read the
other’s journal. Source and object-only builds passed crash recovery,
corruption, concurrency, malformed request and injected sync-failure
checks. The final server binary was byte-identical to the revised binary
used in these timings on each machine. The measurements include TCP
and a filesystem sync for each successful mutation. Journals lived on
the Mac data volume and the Linux worker’s overlay filesystem. Compare
the two revisions within a host.

| Median round trip, µs | M5 Max | Xeon |
| --- | ---: | ---: |
| GET, 1 client | 15.0 → 15.0 | 32.3 → 31.1 |
| GET, 4 clients | 29.0 → 27.5 | 31.9 → 31.8 |
| PUT, 1 client | 46.0 → 46.5 | 141.9 → 133.7 |
| PUT, 4 clients | 119.5 → 125.0 | 511.1 → 500.3 |
| Mixed, 1 client | 17.0 → 17.0 | 30.8 → 30.5 |
| Mixed, 4 clients | 35.0 → 38.0 | 34.0 → 34.3 |

These are medians of 12 block medians. The binaries alternated first place.
For each client a block had 2,048 reads, 128 writes, or 512 requests with
every eighth request a write. The database held 256 keys with 128-byte values.
The M5 four-client PUT p95 rose from 169 to 214 µs. In a fresh 24-block
run with 512 writes per client, both p50s were 114 µs and p95 went from
168 to 166 µs. The slowdown did not repeat. Both sets of samples are retained.

### Concurrent task groups

These ratios compare the [single-use result slots](../../../core/std/sync.md#reserve-a-result-slot)
with publishing under the job lock. Lower is faster. Both arms use the
same compiler, runtime and inputs. The clock includes allocation, launch,
computation, join, collection and disposal.

| Jobs | Workers | Mixing steps per job | M5 Max | Xeon |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 1 | 0 | 0.989 | 1.037 |
| 4,096 | 4 | 0 | 1.023 | 1.116 |
| 4,096 | 1 | 1,024 | 0.999 | 1.001 |
| 4,096 | 4 | 1,024 | 0.997 | 0.784 |
| 3,071 | 3 | 7 | 1.029 | 1.010 |
| 3,071 | 5 | 7 | 1.051 | 1.142 |
| 3,071 | 3 | 384 | 0.919 | 0.862 |
| 3,071 | 5 | 384 | 1.148 | 0.867 |

Each cell is the median of four process-level medians of paired ratios.
The first four rows used 160 pairs per process. The last four used 80 and
different job counts, worker counts and computation. The harness checked
every ordered result against an independent checksum. The five-worker,
384-step M5 case was slower in all four runs, by 10–22%. Scheduling
varied substantially across launches, especially on trivial M5 jobs.

Publication no longer retries or acquires the job lock. A claim uses one
atomic compare-and-exchange. A reservation and a completed result both
exclude new claims, so filling needs no second atomic write. Joining
precedes reading or counting the filled slots. Timing the whole group
cannot attribute the change to any one of these operations.

## Replay

[Baseline](https://github.com/vive-code-lang/vive/tree/850b6252e4) ·
[First paired run](https://github.com/vive-code-lang/vive/tree/a11442b429) ·
[Revised queue](https://github.com/vive-code-lang/vive/tree/c39d65c340) ·
[First typing sweep](https://github.com/vive-code-lang/vive/tree/7afaa5d2fc) ·
[Final compiler](https://github.com/vive-code-lang/vive/tree/35a9be3d56)

Restore the [private observations](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
and recompute the comparisons.

```sh
python3 scripts/artifacts.py restore typed-programs-20261202 --from release
python3 benchmarks/results/2026-12-02-typed-programs/read.py
```

`final.json` contains the last build, export and queue samples and
per-entry claims. The first archive retains the earlier runs, the
declaration sweep and every KV client latency. Each host’s `tasks`
records the first queue before the second atomic write was removed.
`tasks-opt` and `tasks-holdout` use the revised queue. Repetitions 2 and
3 use the first typing-sweep build, and repetition 4 uses the final build.
Scratch paths, compiler commands with local paths and raw admission
diagnostics are omitted. The timing data records the revisions of
extracted checkouts separately when the export tool could not read Git.

To repeat, use built checkouts with Lean 4.19.0. Set `OLD` to the baseline
root, `OUT` to an empty directory and `CC` to the selected Clang. Run
the following from the final checkout. Alternate the build order and use
fresh output directories for subsequent pairs.

```sh
kv=benchmarks/studies/durable_kv/run.py
(cd "$OLD" && python3 "$kv" --arms vive --mode build --cc "$CC" --build-rounds 1 --out "$OUT/before")
python3 "$kv" --arms vive --mode build --cc "$CC" --build-rounds 1 --out "$OUT/after"
python3 "$kv" --arms vive --cc "$CC" --built "$OUT/after" --against "$OUT/before/bin/vive" --blocks 12 --out "$OUT/runtime"
python3 "$kv" --arms vive --cc "$CC" --mode check --prebuilt-deps --against "$OUT/before/bin/vive" --out "$OUT/opaque"
python3 benchmarks/studies/core/range_planning/run.py --stage loops --phase compiler --full \
  --before-core "$OLD/core" --core "$PWD/core" --cache "$OUT/range" --report "$OUT/exports.json" \
  --case pcm --case acyclic --case wide-fields --case planar --case many-loops
python3 core/bench/concurrency/destinations/run.py --before "$OLD/core/std/tasks.vive" --pairs 160 --out "$OUT/tasks.json"
python3 core/bench/concurrency/destinations/run.py --before "$OLD/core/std/tasks.vive" --pairs 80 \
  --jobs 3071 --workers 3 5 --rounds 7 384 --out "$OUT/held-out.json"
```

The longer M5 run used `--mode run --workloads put --workers 4 --put 512 --blocks 24 --seed 20261202`.
The Linux C-export clock used `--cpu 12`.
