# Hash collection histories

Each hash case times a complete table lifetime, including construction and destruction. To measure the effect of reserving capacity, start with the owning set. The two 4,096-key cases perform the same insertions, queries and removals. One requests zero initial capacity, and the other requests space for all 4,096 keys. Compare `ns_per_call` for the two cases.

From the repository root, check the pair before timing it. For prerequisites and revision comparisons, see the [suite guide](../../../../README.md).

```sh
./benchmarks/bench check hash-set-owned-grow-4096 hash-set-owned-reserved-4096
./benchmarks/bench run hash-set-owned-grow-4096 hash-set-owned-reserved-4096
./benchmarks/bench list 'hash-*'
```

## Choose a hash workload

| Question | Selectors | Work in one timed call |
| --- | --- | --- |
| When does reservation pay off for owning keys? | [`hash-set-owned-*`](../std_hash_owned_set/case.toml) | Insert all keys, attempt duplicate insertions at even indices, probe all keys and one miss, take the even keys, then drop the set. Compare grow and reserved at 128 or 4,096 keys. The power-of-two boundary case times 129 keys. |
| Does reservation help a map that replaces values? | [`hash-map-owned-*`](../std_hash_owned_map/case.toml) | Insert all key-value pairs, replace the even-indexed values, probe all keys and one miss, remove the even keys, then drop the map. Grow and reserved both time 128 pairs. The 4,096-pair case reserves up front. |
| How do spare capacity and ownership affect iteration? | [`hash-map-iter-owners-*`](../std_hash_iter_owners/case.toml) | Build a map of 128 word keys with owned values. Dense requests capacity for 128 entries and sparse requests 1,024. Shared iteration borrows each pair and drops the map afterward. Consuming iteration takes and drops each pair. |
| How expensive are collisions and growth? | [`hash-policy-*`](../hash_policy_probe/case.toml) | Insert 256 distinct word keys, retry each insertion, reserve space for 293 more, look up and take every key, then hash a probe with the stored policy. Compare the two reserved shapes for hash distribution and the two collision shapes for initial capacity. |

## What the checks observe

The owning fixtures allocate each query key independently. Eight keys share a group, and their two payload words distinguish them. The digest includes membership results and the fields of every removed key (set) or value (map). Empty and singleton shapes measure the same lifetime at zero and one entry. [Record layout](../../../../../core/bench/owned-collections/records.vive) · [Set client](../../../../../core/bench/owned-collections/set.vive) · [Map client](../../../../../core/bench/owned-collections/map.vive)

The shared driver checks the status and expected digest for each argument tuple in a shape, then repeats the final tuple under the timer. For example, the boundary case checks 127, 128 and 129 keys before timing 129. The policy case has its own driver, which computes an expected digest for the sample seed and advances the seed on successive calls. [Shared driver](history.hpp) · [Set inputs](../std_hash_owned_set/workload.cpp) · [Policy driver](../hash_policy_probe/workload.cpp)

Run `python3 benchmarks/studies/runtime/run.py hash-traversal-heap` from the repository root to compare allocation counts and digests with C++ and Rust. The [set workload](set_iteration/workload.vive) traverses word or owning keys by borrowing or consuming them. Sparse runs reserve eight times the entry count and remove every key whose insertion index is not a multiple of four.

Use the [hash evidence registry](../../../../coverage/hash.json) for earlier measurements. The [original clear protocol](../../../../../core/bench/hash-storage/region/README.md) brackets the clear operation alone.
