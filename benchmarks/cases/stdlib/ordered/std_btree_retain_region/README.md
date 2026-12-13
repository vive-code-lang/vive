# Resident ordered retain

Measure the cost of visiting every entry in an ordered map or set and deciding which entries to keep. Each call builds a fresh tree from ascending keys 1 through 1,024. The timer starts immediately before the retain traversal and stops when it returns. `ns_per_call` covers one traversal, and `ns_per_unit` divides that time by 1,024 input entries, including those removed.

From the repository root, check the alternating-key map case, then compare all three removal patterns for that map. See the [suite guide](../../../../README.md) for prerequisites and revision comparisons.

```sh
./benchmarks/bench check btree-retain-region-map-half
./benchmarks/bench run 'btree-retain-region-map-*'
./benchmarks/bench list 'btree-retain-region-*'
```

## What changes between shapes

The `map` and `set` selectors use the same key order and predicates. The suffix `keep` retains all 1,024 keys, `remove` removes all of them, and `half` keeps the 512 even keys. Each map value starts at `3 × key`. The traversal adds 256 plus the zero-based visit index to the value before making the keep decision. [Case definitions](case.toml) · [Traversal](../../../../../core/bench/btree-retain/cost.vive)

The traversal folds removed entries into a digest while the clock runs. After the clock stops, the client mixes in the visit count and drains surviving entries into the same digest in ascending order. The driver checks that final digest against a fixed expectation for each shape. The `remove` shape therefore includes the cost of folding every entry during traversal, and the `keep` shape folds all entries during readback. [Expected digests](workload.cpp) · [Timer placement](../../../../../core/bench/btree-retain/cost.vive) · [Shared driver](../../queues/std_queue_common/region.hpp)

The C++ control erases through iterators over `std::map` or `std::set`. The Rust control uses `BTreeMap::retain` or `BTreeSet::retain`. Both bracket the traversal at the same point as Vive. For the original 65,536-key inputs and link layouts, see the [retain study](../../../../../core/bench/btree-retain/README.md) and [historical measurements](../../../../coverage/stdlib-stable-retain-clock.json). [C++ control](../../../../../core/bench/btree-retain/cost.cpp) · [Rust control](../../../../../core/bench/btree-retain/cost.rs)
