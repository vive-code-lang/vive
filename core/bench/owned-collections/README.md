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

## Results

Measured at [e998b76](https://github.com/vive-code-lang/vive/tree/e998b767c431889cec33480f92a94cfbbdbe18d1/core) on one pinned logical CPU (30) of an Intel Xeon Platinum 8573C running Linux with glibc 2.39. Vive's generated C and C++20 used Clang 18.1.3; C++ used libstdc++ 14. Rust used rustc 1.88.0 with LLVM 20.1.5. All three used optimization level 3 and targeted x86-64-v3. See the [720 timed samples](timings.tsv), [30 separate allocation audits](allocations.tsv) and [machine and build settings](environment.json). The [earlier three-array results](https://github.com/vive-code-lang/vive/tree/b7632b3d4ef5d95e5c6777ad762a89913355015d/core/bench/owned-collections) are retained separately.

Times are median milliseconds per complete invocation. Each ratio is the median paired Vive/control time, with its 25th–75th percentile range in brackets.

| Collection | Records | Capacity | Vive ms | C++ ms | Rust ms | Vive/C++ | Vive/Rust |
|---|---:|---|---:|---:|---:|---:|---:|
| Deque | 4,096 | Grow | 0.277 | 0.237 | 0.210 | 1.088 [1.056–1.117] | 1.256 [1.237–1.300] |
| Deque | 65,536 | Grow | 3.990 | 3.970 | 3.699 | 1.009 [0.980–1.035] | 1.095 [1.045–1.115] |
| Map | 4,096 | Grow | 0.703 | 0.872 | 0.593 | 0.789 [0.756–0.826] | 1.214 [1.189–1.220] |
| Map | 65,536 | Grow | 14.315 | 24.736 | 14.320 | 0.580 [0.572–0.589] | 1.002 [0.981–1.025] |
| Map | 4,096 | Reserve | 0.564 | 0.799 | 0.468 | 0.694 [0.674–0.750] | 1.197 [1.146–1.249] |
| Map | 65,536 | Reserve | 12.028 | 21.487 | 11.951 | 0.555 [0.547–0.568] | 1.006 [0.983–1.027] |
| Set | 4,096 | Grow | 0.592 | 0.714 | 0.402 | 0.859 [0.809–0.888] | 1.545 [1.481–1.572] |
| Set | 65,536 | Grow | 10.549 | 18.377 | 8.053 | 0.565 [0.559–0.578] | 1.288 [1.233–1.319] |
| Set | 4,096 | Reserve | 0.392 | 0.652 | 0.283 | 0.637 [0.593–0.653] | 1.448 [1.377–1.473] |
| Set | 65,536 | Reserve | 8.435 | 15.870 | 6.681 | 0.530 [0.524–0.543] | 1.259 [1.241–1.284] |

At 65,536 records, the map's median paired Vive/Rust ratios were within 1% of 1.0 under both capacity policies. Its paired Vive/C++ ratios corresponded to 42–45% less time. The deque was within 1% of C++ and took about 10% longer than Rust. The set took 26–29% longer than Rust and 44–47% less time than C++. At 4,096 records, Rust led all five cases: Vive took about 20% longer for the map and 45–55% longer for the set. These comparisons apply to the stated traces and host.

All 30 allocation audits balanced allocations and frees. For the large case each implementation created 131,072 deque payloads, 294,913 map key/value payloads, or 196,609 set key payloads. For either map or set, Vive allocated 15 tables with growth and one with reserve, in addition to the payloads. Rust allocated 16 tables with growth and one with reserve.

The [Callgrind profile](profile.tsv) measured one 4,096-record invocation inside each exported entry, separately from timing. In the reserved set Vive executed slightly fewer instructions than Rust (4.00 versus 4.10 million), but did more writes (657,352 versus 529,733). Callgrind simulated 29,368 versus 21,309 L1 data read misses and 13,059 versus 3,043 conditional branch misses. These identify places to investigate; the simulated counts do not establish how much time each cost. Reproduce with `python3 bench/owned-collections/profile.py --bin-dir /tmp/vive-owned-collections --out /tmp/owned-collections-profile.tsv` after building the binaries above.
