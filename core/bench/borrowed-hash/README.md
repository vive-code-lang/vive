# Borrowed hash-table lookups

[Release timings and allocation counts](RESULTS.md) · [Read and write probe comparison](PROBE_RESULTS.md)

`check.py` compares [immutable structural hashes](probe.vive) with an independent word-stream oracle while a nested span and a resource awaiting settlement are live. `check_collections.py` exercises the [public getters](collections.vive) with separate, equal query owners and a pair of unequal keys with the same full hash. The caller frees the query, reads the original resident, and queries again using the resident key. Both native checks support `--sanitize`.

The [map](borrowed_map.vive) and [set](borrowed_set.vive) benchmarks use the ordered collections’ workload and digest. Each run grows a collection from empty, inserts `n` two-word owned keys and probes it `n` times in ascending or permuted order. Modes 0 and 1 hit three quarters of the keys. Modes 2 and 3 hit one quarter. Every transient query owns two words and is freed before observing the result. Destruction is timed. [Key and query construction](../borrowed_lookup/inputs.vive) · [Digest oracle](../borrowed_lookup/oracle.py) · [Ordered workload](../borrowed-tree/README.md)

Rust uses `std::collections::HashMap` and `HashSet`. C++ uses `std::unordered_map` and `std::unordered_set`. Their hashers fold the owner length and each word with the same FNV step and final mixer as Vive. The results apply to this deterministic hash. An independent allocator pass requires balanced frees and exactly `3n` two-word owners for maps or `2n` for sets.

Run from `core/` on a free core. Each of the 24 blocks includes four complete lifecycles per implementation, with all six implementation orders balanced.

```sh
CC=gcc python3 bench/borrowed-hash/check.py --sanitize
CC=gcc python3 bench/borrowed-hash/check_collections.py --sanitize
CC=clang CXX=clang++ RUSTC=rustc python3 bench/borrowed-hash/measure.py \
  --out /tmp/vive-borrowed-hash --source-revision "$(git rev-parse HEAD)" --cpu 30
```

To compare a probe change, give `compare_probes.py` the previous revision's built `core/` directory. It exports both Vive variants, checks four allocation arms, and times the borrowed map alongside the existing insert, replace and take workloads in grow and reserve modes. Both runs use the same native clock and target flags.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/borrowed-hash/compare_probes.py \
  --previous-core /tmp/previous-vive/core --previous-revision "$previous_revision" \
  --source-revision "$(git rev-parse HEAD)" --out /tmp/vive-map-probes --cpu 30
```
