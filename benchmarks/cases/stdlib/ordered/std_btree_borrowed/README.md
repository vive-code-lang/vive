# Ordered-collection benchmarks

The [ordered-map client](../std_btree_bulk/lifecycle.vive) uses the [lifecycle driver](lifecycle.hpp) in this directory to measure a split or an append. Each timed call builds the input maps, performs the operation, then drains both results in key order. Read `ns_per_call` as the cost of that entire sequence. For the cost of traversing a tree already in memory, use the [retain cases](../std_btree_retain_region/README.md).

From the repository root, check and time the midpoint split and both append shapes. See the [suite guide](../../../../README.md) for prerequisites and revision comparisons.

```sh
./benchmarks/bench check btree-split-midpoint 'btree-append-*'
./benchmarks/bench run btree-split-midpoint 'btree-append-*'
```

## Where the keys end up

The left input contains 128 even keys from 0 through 254 with values `key + 2,000,000`. An append builds a second map of 128 entries with values `key + 3,000,000`. The different values expose which input wins a duplicate. [Case definitions](../std_btree_bulk/case.toml)

| Selector | Operation | Result before draining |
| --- | --- | --- |
| `btree-split-midpoint` | Split at key 128. | The left map holds the 64 keys below 128. The right map holds the 64 keys from 128 onward. |
| `btree-append-interleaved` | Append the odd keys from 1 through 255. | The left map holds all 256 keys. The right map is empty. |
| `btree-append-equal` | Append a second copy of every even key. | The left map holds 128 keys with the incoming values. The right map is empty. |

## How the driver detects a wrong result

The clients fold each key and value into a digest and insert a marker between the left and right maps. Moving the pivot to the wrong side changes the digest even when the combined sequence of keys is correct. The driver checks expected digests for input sizes 0, 16 and 128 in each arm before repeating the 128-entry input. The controls implement the same partition and duplicate rules using C++ `std::map` and Rust `BTreeMap`. [Expected digests](../std_btree_bulk/workload.cpp) · [C++ control](../std_btree_bulk/baseline.cpp) · [Rust control](../std_btree_bulk/baseline.rs)

The [original split and append study](../../../../../core/bench/btree-order/README.md) includes clocks that bracket just the operation. See the [ordered evidence registry](../../../../coverage/ordered.json) for earlier borrowed lookups, allocation counts and instruction measurements.
