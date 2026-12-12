# Descending string keys: keep one field serial

A fresh worker per key lost on every paired comparison. Even the smallest split/stock ratio was 467x in the first run (rounded); the second run also lost every pair. Do not widen Surface traversal or change the Core scheduler for this caller. DefraDB must complement the old byte, which the experimental literal visitor cannot express; even a working parallel complement was the wrong granularity here.

## What was sized

One observation is the actual byte range after the descending marker: escaped UTF-8 plus the two-byte terminator. It excludes prefix, marker and document ID. Each row appears once. Counts and nearest-rank percentiles describe these complete named populations, not all DefraDB installations or requests.

| Population | Fields | Median bytes | p95 | p99 | Max |
| --- | ---: | ---: | ---: | ---: | ---: |
| Chinook track name | 3,503 | 16 | 34 | 57 | 125 |
| Chinook album title | 347 | 21 | 57 | 78 | 97 |
| Chinook artist name | 275 | 16 | 60 | 84 | 87 |
| DefraDB four-writer labels | 1,024 | 24 | 24 | 24 | 24 |

The first three use every row of a pinned public database, not invented strings sampled at selected lengths. The last replays four writers' complete attempted label stream, not their committed writes: the stock benchmark indexes it ascending. We applied descending encoding to those same bytes. No production trace or confidential document was used.

## Complete field encoding

Median wall ns/key, first run, including output allocation, escapes, traversal, consuming and dropping the result. The one-child arm includes a real OS thread start and join per field. It and the serial Vive arm use the same shared C ABI and generated complement. Fusion is an alternative Rust implementation, not a Vive pass.

| Population | Stock Rust | Serial Vive | One child per tail | Fused Rust |
| --- | ---: | ---: | ---: | ---: |
| Track | 81.16 | 81.89 | 49,084.41 | 75.87 |
| Album | 88.45 | 92.96 | 47,733.33 | 82.46 |
| Artist | 81.98 | 85.81 | 48,475.96 | 74.59 |
| Writer label | 86.03 | 91.33 | 49,743.73 | 72.70 |

The serial Vive/stock paired ranges included parity in all four populations, both runs. Fusion beat stock in all 24 paired writer-label blocks across the two runs, but not consistently on music metadata. Do not infer a general fusion or database speedup. Every implementation was compared with independent expected full bytes before timing, including prefix and marker; the split did not trade correctness for speed.

## Move the scheduling boundary to independent keys

Both batch arms encoded all 3,503 shuffled track names with the *same serial Vive function*, returning the same keys in input order. The comparison is one new worker per batch versus no worker, not parallelism within a string. Both arms paid for ordered output allocation and destruction. Empty, singleton and partial final batches were checked.

| Keys per batch | Serial ns/key | Split ns/key | Median paired split/serial | Min-max paired ratio |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 76.05 | 3,648.84 | 47.33 | 42.93-55.97 |
| 128 | 80.11 | 517.66 | 6.42 | 4.51-10.72 |
| 512 | 80.05 | 195.11 | 2.48 | 1.99-2.74 |
| 3,503 | 90.44 | 76.02 | 0.87 | 0.78-1.10 |

At 3,503 keys the initial four-pass median ratio was 0.92, with one of 12 pairs above parity. Lengthening to 64 passes per sample gave 0.87, again faster in 11 of 12 pairs. These are observed paired ranges, not confidence intervals. This is a candidate for a **bulk index-build** test with an independent ordered-posting oracle, not a break-even threshold for a server. Neither run includes the storage engine, updates, commit, cancellation, persistent pools or throughput under competing writers.

## Reproduce and inspect

[Commands, input hashes, boundaries and shuffle/rotation scheme](../../studies/defradb/descending_keys/README.md). Linux x86-64 WSL2, Intel Core Ultra 9 185H, six visible CPUs; Clang 18.1.8 `-O2`, rustc 1.98.0 `-O`. Prebuilt native Surface and Core tools from the historical tools checkout, not rebuilt current compiler binaries; the reports include both binary digests and hashes for the emitted Core and C. DefraDB Rust producer `76e33a06a85d4e5108a59f2aac92070df70e51de`; Chinook data `7f67772503d71ba90f19283c38e93923addb43fa`. Seeds 37, 91 and 173. The initial RAM-namespace invocation exited 2 before the driver opened because its working directory was unset; explicitly setting it fixed the launch. The following runs all exited 0:

- `run.json`: field experiment, `52c99c43f7`, 192 arm/block measurements.
- `replay.json`: field rerun, `465d6ed322`, 192 measurements.
- `batch.json`: initial batch experiment, `465d6ed322`, 96 measurements.
- `batch-long.json`: longer whole-batch replication, `7bf3b316c5`, 96 measurements.

The [immutable archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/descending-keys-20261212.tar.gz) contains timings, size histograms and tool identities, not input records. Archive SHA-256: `7b7e896518bda715efb233669e16703c796da04f184b5d6d7e6ce384878215b3`.

```sh
python3 scripts/artifacts.py restore descending-keys --from release
jq '.cohorts | map_values(.paired_ratio_min_median_max)' benchmarks/results/2026-12-12-descending-keys/batch-long.json
```
