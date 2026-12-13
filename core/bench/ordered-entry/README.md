# Owned B-tree entry lifecycles

[Release timings and allocation counts](RESULTS.md)

The [entry workload](entry.vive) starts with an empty map, builds it through vacant entries and then opens one more entry per input key. In the hit-heavy workload, three quarters of the probes hit. In the miss-heavy workload, one quarter hit. A hit reads the original resident key and value, then replaces the value. A miss closes the vacant ticket and reads the returned key. A final least-key drain reads every binding in order. Both the initial build and later probes run in ascending or affine-permuted order at 4,096 and 65,536 entries.

Every key, query and value owns two independently allocated words. On a hit, all three methods release the equal incoming query and keep the resident key. Rust uses `BTreeMap::entry`. C++ uses `std::map::lower_bound` and hinted insertion, and calls the pair constructor out of line so the optimizer keeps transient query allocations. Vive uses the public occupied and vacant tickets. The untimed allocator counts initial keys and values, all query keys, and one replacement value per hit, and checks balanced frees in each language. Timings include allocation, mutation, ordered draining and destruction.

Run from `core/` with a free physical core. The independent Python model constructs the key order by modular addition, tracks bindings and checks both words of each observed owner. Small cases also run in the Vive interpreter.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/ordered-entry/measure.py \
  --out /tmp/vive-ordered-entry --source-revision "$(git rev-parse HEAD)" --cpu 30
```
