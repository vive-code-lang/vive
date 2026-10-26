# Deques, maps and sets of owned records

These workloads time the complete collection lifecycle, including the destruction of items left inside. Compare [checked Vive](../../std/), [C++20](collections.cpp) and [Rust](collections.rs) standard libraries. The native binaries call the same scalar ABI and return a digest of values they read.

- [Deque](deque.vive): push `n` records at the back, remove the first half, alternate `n` front/back insertions, then alternate `n` back/front removals. This wraps and grows the ring while it holds live records. Each pop folds the moved record's tag and both owned payload words. The remaining half is destroyed in the deque. Vive and Rust start at capacity four; `std::deque` chooses its own blocks and has no reserve API, so only the growing case is comparable.
- [Map](map.vive): insert `n` distinct owned keys and values of a different record type; replace every even key's value with a newly constructed record. Probe each key and one missing key, then remove the even keys and fold the moved values. Destroy the surviving entries in the table.
- [Set](set.vive): insert `n` keys, then attempt an independently allocated duplicate for every even key. Probe the same hits and miss as the map, then take each even key and fold the actual stored record. The remaining keys are dropped when the set is destroyed.

Each [key and value](records.vive) owns a separate two-word heap array. For index `i`, the key is `{group: i >> 3, payload: [i & 1, (i >> 1) & 3]}`. Different keys share the same scalar tag and can also share their first payload word. Every comparison checks structural equality and every query constructs a fresh owner. All three implementations use the same deterministic hash: begin at 14695981039346656037, append group, payload length and all payload words using `h = (h ^ word) * 1099511628211`, then apply the SplitMix64 final avalanche. All arithmetic wraps at 64 bits. Map and set are each tested with ordinary growth and with capacity reserved for `n` logical entries; the underlying table implementations choose their own allocation sizes.

Vive stores each key, value and cached hash in a single bucket array. The set uses an empty record as its value. In a [controlled layout comparison](bucket-layout.tsv), changing only the earlier [three-array table](https://github.com/vive-code-lang/vive/blob/b7632b3d4ef5d95e5c6777ad762a89913355015d/core/std/owned_hash_map.vive) reduced median map time by 20% with growth and 16% when reserved. Set time fell by 17% and 24%, respectively. Each case had 12 paired blocks on CPU 34, with both execution orders equally represented and four complete 65,536-record runs per sample. Both versions used the same workload and release compiler. A separate [set-marker trial](set-marker.tsv) measured the empty value against a word on the earlier three-array layout; it does not measure the size of the current table.

Run from `core/` with the pinned Lean toolchain, Clang, Clang++ and Rust. Choose a Linux CPU in the machine's affinity mask:

```sh
python3 bench/owned-collections/run.py --out /tmp/vive-owned-collections --cpu 30
```

The [runner](run.py) checks nine counts, including zero, odd counts and the two timed sizes, against an independent [Python model](oracle.py). At the seven smallest counts the Vive reference interpreter must agree as well. A separate glibc build interposes allocation calls; it checks that payload allocations were materialized and that allocations and frees balance. Allocation tracing and language histories are disabled for timing.

The same [C clock](../owned-vector/driver.c) measures eight whole invocations per sample, excluding process startup and I/O. For each of 24 paired blocks the order of the ten workloads is shuffled; every possible C++/Rust/Vive order occurs once per group of six blocks for each workload. Every timed digest is checked. Ratios below one favor Vive; the tables report medians and interquartile ranges of paired ratios, rather than ratios of aggregate medians.

## Results for the three-array baseline

The following run was taken at [b7632b3](https://github.com/vive-code-lang/vive/tree/b7632b3d4ef5d95e5c6777ad762a89913355015d/core/bench/owned-collections). The layout comparison above measures the new table separately.

Measured on one pinned logical CPU (30) of an Intel Xeon Platinum 8573C running Linux with glibc 2.39. Vive's generated C and C++20 used Clang 18.1.3; C++ used libstdc++ 14. Rust used rustc 1.88.0 with LLVM 20.1.5. All three used optimization level 3 and targeted x86-64-v3. See the [720 timed samples](timings.tsv), [30 separate allocation audits](allocations.tsv) and [machine and build settings](environment.json).

Times are median milliseconds per complete invocation. Each ratio is the median paired Vive/control time, with its 25th–75th percentile range in brackets.

| Collection | Records | Capacity | Vive ms | C++ ms | Rust ms | Vive/C++ | Vive/Rust |
|---|---:|---|---:|---:|---:|---:|---:|
| Deque | 4,096 | Grow | 0.295 | 0.268 | 0.237 | 1.071 [1.060–1.100] | 1.249 [1.241–1.275] |
| Deque | 65,536 | Grow | 4.374 | 4.241 | 4.016 | 1.030 [1.011–1.057] | 1.101 [1.059–1.120] |
| Map | 4,096 | Grow | 0.845 | 0.926 | 0.591 | 0.928 [0.921–0.933] | 1.426 [1.417–1.437] |
| Map | 65,536 | Grow | 19.848 | 26.158 | 15.317 | 0.761 [0.743–0.787] | 1.315 [1.275–1.344] |
| Map | 4,096 | Reserve | 0.668 | 0.866 | 0.500 | 0.765 [0.761–0.775] | 1.331 [1.324–1.349] |
| Map | 65,536 | Reserve | 15.451 | 22.762 | 12.689 | 0.686 [0.681–0.694] | 1.214 [1.195–1.230] |
| Set | 4,096 | Grow | 0.664 | 0.743 | 0.417 | 0.888 [0.877–0.899] | 1.609 [1.596–1.623] |
| Set | 65,536 | Grow | 15.063 | 19.204 | 8.847 | 0.778 [0.751–0.806] | 1.701 [1.669–1.760] |
| Set | 4,096 | Reserve | 0.513 | 0.677 | 0.300 | 0.745 [0.729–0.753] | 1.693 [1.673–1.714] |
| Set | 65,536 | Reserve | 11.973 | 16.721 | 7.107 | 0.709 [0.700–0.727] | 1.668 [1.634–1.700] |

At 65,536 records, Vive's deque took 3% longer than C++ and 10% longer than Rust. Vive's map and set took 22–31% less time than C++ across both capacity policies; against Rust, the map took 21–32% longer and the set took 67–70% longer. These results cover the traces above on this host.

All 30 allocation audits balanced allocations and frees. For the large case each implementation created 131,072 deque payloads, 294,913 map key/value payloads, or 196,609 set key payloads. Reserving the large map or set cost Vive three table allocations and Rust one in addition to those payloads. A language's native table chooses its own storage strategy, so total allocations need not match.

The [Callgrind profile](profile.tsv) measured one 4,096-record invocation inside each exported entry, separately from timing. In the reserved set, Vive executed 5.19 million instructions versus Rust's 4.10 million, with 1.29 million versus 0.89 million reads and 0.92 million versus 0.53 million writes. Callgrind simulated 34,663 versus 21,290 L1 data read misses and 13,396 versus 3,044 conditional branch misses. This identifies table access and branching as places to investigate; simulated counts cannot apportion the wall-clock gap. Reproduce with `python3 bench/owned-collections/profile.py --bin-dir /tmp/vive-owned-collections --out /tmp/owned-collections-profile.tsv` after building the binaries above.
