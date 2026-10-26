# Derived structural keys

`value.hash` and `value.eq` lower to ordinary checked Vive procedures before the interpreter or native emitter runs. [The library](../../std/structural_keys.vive) supplies word/owner folding, equality, the seed and finalizer; the compiler derives record traversal and resolves concrete procedure instances. `CKeys.lean` and `runtime/values_hash.h` are removed. Allocation, layout and destruction still use the C adapter. This is not a full runtime removal or a new compiler-correctness theorem.

Run from `core/`:

```sh
lake build nativeC vive
.lake/build/bin/vive check std/structural_keys.vive
python3 bench/derived-keys/check.py --sanitize
python3 bench/owned-vector/check.py --sanitize
python3 bench/owned-collections/check.py --sanitize
```

The key suite checks 17 cases against fixed known answers and an independent Python hash: empty records, wrapping word hashes, output/input aliasing, self-equality, nested private records, generic and phantom parameters, both equality outcomes, empty owners and original allocation disposal. `--baseline-bin-dir` also runs it against an archived compiler and its matching runtime. The interpreter now charges fuel for each derived instruction, including array traversal.

Lake tracks the embedded library as an explicit text input. An isolated [incremental rebuild probe](results/template-rebuild.json) changed only the source hash seed, rebuilt `Vive.Values.Run`, and observed the new result through the actual compiler modules; restoring the source restored the original result. Without the dependency, Lake could keep an old embedded library after a source-only edit. Independently rebuilt Linux code also passed ten fixed hash/ownership cases, and a separate GCC ASan/UBSan sweep of the final generated sources passed all 310 single-allocation denial positions at both O1 and O3.

## Measured compiler change

**Historical experiment, not an accepted performance gain.** Subsequent uninstrumented Clang testing found that allocation elimination can also erase an observable refusal: an `owner.from`/drop client returned its success value without calling a deliberately failing allocator. Instrumented tests below do not establish that release behavior. The allocation boundary must preserve the failure outcome, and the comparison must be repeated with that same boundary on both compiler versions before claiming a safety-preserving speedup. The original data is retained to explain the finding.

Baseline: `08d3c7ada0edcb57104d01f9827a6debe6a2cf9c`. Candidate: `ba754bdd8f8a1c416304dfbd0ef7c8b24838e867`. Both compile the unchanged baseline collection workload: construction, duplicate/replacement operations, hit/miss queries, extraction and destruction. Inputs are created inside the timed call. This is a comparison between two Vive compiler implementations, not a Rust comparison or an actual DefraDB query benchmark.

On one Linux x86-64 host, pinned to CPU 95, Clang 18.1.3 compiled each generated file with `-std=c11 -O3 -march=x86-64-v3 -DVIVE_OBSERVE=0` and its matching runtime. The existing [driver](../owned-vector/driver.c) uses `CLOCK_MONOTONIC`. Twelve paired blocks alternate execution order, eight complete calls per sample. The final source-library refactor produced the same optimized map/set instruction bytes as the measured candidate. All five workload variants matched the independent [Python oracle](../owned-collections/oracle.py) at nine sizes, including 65,536.

| 65,536 records | Median candidate/baseline time | Observed IQR |
| --- | ---: | ---: |
| Deque | 1.014 | 0.981–1.027 |
| Map, growing | 0.966 | 0.935–0.990 |
| Map, reserved | 0.994 | 0.964–1.004 |
| Set, growing | 0.909 | 0.898–0.923 |
| Set, reserved | 0.875 | 0.857–0.894 |

These are ratios of paired elapsed times; lower is faster. The IQR is sample spread, not a confidence interval. The initial 4,096-record growing-map median was slower (1.117). A follow-up with 24 pairs and 128 calls per sample instead gave 0.957 growing and 0.905 reserved. Both cohorts are retained; this variation prevents a precise small-map speed claim. Shared-host conditions and one workload limit all of these results.

The separate glibc allocation audit found 98,305 fewer allocation/free pairs for each large map/set trace. That equals the number of temporary query owners: `n + ceil(n/2) + 1`. Independent optimized-IR inspection found those allocations removed while insertion allocations remained. Scalar source equality lets Clang avoid materializing those temporary arrays. This is a change in executed allocation work, not just faster hash arithmetic. The deque allocation counts are unchanged. Tests using explicit allocator hooks separately preserve denial and cleanup observability; uninstrumented timings do not establish allocation-failure equivalence.

Raw [timings](results/timings.tsv), [longer small-map follow-up](results/focused-map.tsv), [allocation counts](results/allocations.tsv), [summary](results/summary.json) and [environment](results/environment.json) retain both results. Generated C, optimized objects and the exact experiment scripts remain in the owner’s retained experiment packet rather than the source tree.
