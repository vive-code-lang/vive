# DefraDB Flat search

This guide includes retained study recipes. Run `./benchmarks/bench study` for the current maintained selectors. For an older selector, search `./benchmarks/bench coverage QUERY --details` and use the direct driver or the [frozen benchmark checkout](../../README.md#historical-performance-evidence). Historical commands and results below describe their original study boundaries.

The pinned DefraDB Flat engine scans 4,096 nodes in its real `MemoryNodeStore`. The Euclidean metric, tombstones, admission predicate and repeated coordinates produce 3,084 admitted node IDs and exact distance-bit pairs. Both compressed streams are the original dumps from Vive revision `891a340f1` and Rust DefraDB `76e33a06a85d4e5108a59f2aac92070df70e51de`. The [original timing rows](timing.jsonl.gz) are retained byte for byte from `891a340f10061f0765eb85cb5f622b58752b64db:core/bench/heap-topk/results/timing.jsonl.gz` under the [Vive license](../../../LICENSE).

Run `./benchmarks/bench run flat-rank-8d-k8-fused flat-rank-8d-k8-composed` from the repository root for the prepared-stream comparison. Each Core compiler receives the same retained fused heap operation and the same distance keys. The C++ fused arm uses the original ranking control and Rust uses guarded `BinaryHeap::peek_mut`. The composed arms append each candidate and pop the excess maximum. Corpus loading and checking all neighbor IDs and distance bits happen before the clock. The fast case makes one native call per stream. The retained Rust host calls a typed method for each offer and pop, so its five-arm runner also measures those crossings.

For a whole-engine measurement, use the original five-arm `ranked` executable. The pinned component build needs the matching Rust DB release artifacts, owning-export host and Rust binding renderer. Its original build commands and identities are retained under `core/bench/heap-topk/results/` at `891a340f1`. The quick runner verifies the dumped streams, raw float-order cases, original DB result and every arm's digest before reporting per-query time.

```sh
python3 benchmarks/studies/defradb_flat/run.py --exe BUILD/ranked --check-only
python3 benchmarks/studies/defradb_flat/run.py --exe BUILD/ranked --scope engine --blocks 3 --calls 4 --out flat.json
python3 benchmarks/studies/defradb_flat/run.py --archived --scope both --out historical-flat.json
```

The fresh run includes stock and guarded Rust, Clang++, composed Vive and fused Vive. Each invocation builds the same store outside its measured interval. The archive command regrades the saved native samples and recomputes their paired medians. A prepared-stream timing measures ranking alone. The whole-engine timing also includes the store, admission and distance computation.
