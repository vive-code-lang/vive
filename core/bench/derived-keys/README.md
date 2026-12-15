# Derived structural keys

The compiler derives one checked worker for each key operation and concrete type that needs a traversal. A comparison of a slot with itself needs none. On words, `value.eq` and `value.cmp` each use one primitive instruction, including in generic helpers. [`smaller`](../../tests/integration/integers/kernels.vive) uses the order to choose a value. The [SDK](../../std/structural_keys.vive) exposes the same word and owner operations for explicit calls.
Debug stepping identifies each derived instruction by its generated worker and row. An explicit fault reports the original instruction in the submitted code.
Derived integer comparisons read both values. The owner workers traverse the words in place. Their equality test checks the length first. Their ordering test stops on the first difference and compares lengths for equal prefixes.
Allocation, layout and destruction use the C adapter.

`value.cmp out left right` compares structural keys and writes 0, 1 or 2 for less, equal or greater. Words use unsigned order. Owners compare lexicographically and a proper prefix sorts first. Records compare fields in declaration order until the first difference. Both keys remain live. A word result may alias an input, and comparing an input with itself yields 1. The checker applies the same `K:key` restriction as hashing and equality. Concrete word comparison is non-faulting, so it can run while an unrelated resource is live. The checker conservatively applies fault custody to comparison of distinct owner, record or generic slots.

The [key library](library.vive) publishes an opaque packet, a constructor
and a reader. The [client](keys.vive) compares and hashes two packets and
reads both payloads through the library. It also checks aliases, an empty
record, a phantom type parameter and an outstanding mandatory resource.

The generic `same` and `digest` helpers read their key inputs. They accept the packet without copying its owned payload.
`same<K:key>` also accepts two words. From the repository root,
run `./vive coverage core/bench/derived-keys/keys.vive same_words`.
The `renderedExport` proof covers the caller and the word guard in the specialized `same`.
`same_words` returns 1 for equal inputs and 0 when any bit differs.

A single worker hashes an integer by value or by reference. It folds one
64-bit word into the seed and applies the finalizer. A negative integer
contributes its sign-extended bits. In [`signed_view`](keys.vive),
`ref.hash` reads the minimum `i32` through a shared reference.
An owner or record hash calls a separate fold. An owner contributes
its length and each element. A record contributes its fields in order.
For a generic call with an `i32` key, run
`./vive coverage core/bench/derived-keys/keys.vive signed_digest`.
Both `signed_digest` and `word_alias` have a `renderedExport` proof.

In `word_alias`, `value.hash result result` snapshots the old result before
writing its hash. The input still holds a copy of the same word. From
`proofs/lean`, run `lake lean checks/StructuralKeys.lean` to check that
the independently interpreted source and the selected worker read the
same slot for this snapshot.

## Exercise key derivation

The [word fixture](keys.vive) hashes each integer from 0 through 3,499 and combines the results with XOR. The interpreter charges fuel for each derived instruction, including traversal of the key. From `core/` with the [Core tools](../README.md) built, run

```sh
.lake/build/bin/vive run bench/derived-keys/keys.vive repeated_word_hash 3500 --fuel 500000
```

The JSON reports `"status":"ok"` and `"result":5211862044937575724`. Run `python3 bench/derived-keys/check.py` to check all 27 cases. The runner uses this fuel limit for the repeated hash and compares the Reference result, native result and allocation counts with the independent expectations. [Key checks](check.py)

With `--baseline-bin-dir /path/to/other/core/.lake/build/bin`, the runner
replays the same expectations against the other checkout’s client, compiler
and runtime. This lets a draft compiler use its original spelling.

For collection clients of the key operations, run the [vector](../owned-vector/README.md) and [hash collection](../owned-collections/README.md) checks from `core/` with GCC and its ASan/UBSan runtimes installed.

```sh
CC=gcc python3 bench/owned-vector/check.py --sanitize
CC=gcc python3 bench/owned-collections/check.py --sanitize
```

An earlier compiler loaded the seed from SDK source. Its [incremental rebuild probe](results/template-rebuild.json) changed and restored the seed and observed both results through the compiler modules. Independently rebuilt Linux code also passed ten fixed hash/ownership cases, and a separate GCC ASan/UBSan sweep of the final generated sources passed all 310 single-allocation denial positions at both O1 and O3.

## Comparison with allocation refusal preserved

Both compiler versions now use the same corrected allocation boundary. The boundary preserves each allocation result, including refusal, even when the program immediately drops the value. On Clang/GCC this uses a tied register constraint, with no additional call or hardware fence. It does not require unused payload stores to survive optimization.

The unchanged collection workloads create their inputs inside the timed call, then construct, query, replace, extract and destroy their contents. At 65,536 records, the median new/old time ratios were:

| Workload | Median ratio | Observed IQR |
| --- | ---: | ---: |
| Deque | 0.987 | 0.969–1.014 |
| Map, growing | 1.013 | 0.997–1.041 |
| Map, reserved | 0.999 | 0.966–1.018 |
| Set, growing | 1.010 | 0.995–1.034 |
| Set, reserved | 1.007 | 0.987–1.024 |

These measurements show no clear performance change from moving the key algorithms into Vive. They do not establish equivalence within a fixed margin. All ten workload/size IQRs cross 1; IQRs describe sample spread, not confidence intervals. This is a before/after Vive compiler comparison on one shared Linux host, not a Rust comparison or a DefraDB query benchmark.

There are 24 balanced paired blocks, five workload variants, and two sizes (4,096 and 65,536): 480 raw samples. Each small sample contains 32 complete calls, each large sample eight. Clang 18.1.3 uses `-O3 -march=x86-64-v3`, pinned to CPU 95, without allocator instrumentation during timing. All five variants match the independent Python oracle at nine sizes. A separate allocation audit finds identical allocation/free counts on both versions, including every required temporary key allocation, at 33 and 65,536 records.

The final result-only runtime header produces exactly the same complete relocatable objects as the measured header for all six version/workload combinations. Regenerating the candidate from the current compiler also produces the same objects. This verifies that the completed cohort still measures the selected code after library reorganization and shared allocator-helper integration; it is not a new timing run.

Raw [timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/derived-keys/results/allocator-preserving/timings.tsv), [allocation counts](results/allocator-preserving/allocations.tsv), [summary](results/allocator-preserving/summary.json), [environment](results/allocator-preserving/environment.json), and [object comparison](results/allocator-preserving/objects.json) retain this corrected cohort. The original compiler control is `08d3c7ada0edcb57104d01f9827a6debe6a2cf9c`; the key implementation is `ba754bdd8f8a1c416304dfbd0ef7c8b24838e867`. The same allocation repair is applied to both controls.

## Earlier experiment

**Historical experiment, not an accepted performance gain.** Subsequent uninstrumented Clang testing found that allocation elimination can also erase an observable refusal: an `owner.from`/drop client returned its success value without calling a deliberately failing allocator. Instrumented tests below do not establish that release behavior. The corrected comparison above preserves the failure outcome and applies the same boundary to both compiler versions. The original data is retained to explain the finding.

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

Raw [timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/derived-keys/results/timings.tsv), [longer small-map follow-up](results/focused-map.tsv), [allocation counts](results/allocations.tsv), [summary](results/summary.json) and [environment](results/environment.json) retain both results. Generated C, optimized objects and the exact experiment scripts remain in the owner’s retained experiment packet rather than the source tree.
