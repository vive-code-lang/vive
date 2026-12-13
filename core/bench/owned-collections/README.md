# Deques, maps and sets of owned records

Use `hash-map-owned-grow` for the map lifecycle. Compare `hash-set-owned-grow-4096` with `hash-set-owned-reserved-4096` to isolate the set’s reservation policy at a fixed size. The study below includes the deque and a second set of measurements with permuted keys. [Run a collection comparison](../collections/README.md#measure-a-change) · [Case definition](../../../benchmarks/cases/stdlib/hash/std_hash_owned_set/case.toml)

These workloads time the complete collection lifecycle, including the destruction of items left inside. Compare [checked Vive](../../std/), [C++20](collections.cpp) and [Rust](collections.rs) standard libraries. The native binaries call the same scalar ABI and return a digest of values they read.

- The [deque](deque.vive) pushes `n` records at the back, removes the first half, alternates `n` front/back insertions, then alternates `n` back/front removals. This wraps and grows the ring while it holds live records. Each pop transfers a value to the [digest function](records.vive), which reads both payload words, folds the tag and words, and releases the value. Dropping the deque destroys the remaining records. Vive and Rust start at capacity four. `std::deque` chooses its own blocks and has no reserve API, so only the growing case is comparable.
- The [map](map.vive) inserts `n` distinct owned keys and values of a different record type, then replaces every even key's value. It probes each key and one miss. For each even key, it removes the resident value, releases the query and folds the value into the digest. Dropping the map destroys the surviving entries.
- [Set](set.vive): insert `n` keys, then attempt an independently allocated duplicate for every even key. Probe the same hits and miss as the map, then take each even key and fold the actual stored record. The remaining keys are dropped when the set is destroyed.

Each [key and value](records.vive) owns a separate two-word heap array. For index `i`, the key is `{group: i >> 3, payload: [i & 1, (i >> 1) & 3]}`. Different keys share the same scalar tag and can also share their first payload word. Every comparison checks structural equality and every query constructs a fresh owner. All three implementations use the same deterministic hash: begin at 14695981039346656037, append group, payload length and all payload words using `h = (h ^ word) * 1099511628211`, then apply the SplitMix64 final avalanche. All arithmetic wraps at 64 bits. Map and set are each tested with ordinary growth and with capacity reserved for `n` logical entries; the underlying table implementations choose their own allocation sizes.

The map stores a cached hash, key and value in each occupied bucket. The set stores keys in indexed slots and follows bucket chains in a separate word array. Both implement their algorithms in [checked Vive source](../../std/owned-collections.md). The [earlier layout trial](bucket-layout.tsv) compared two map layouts while the set still shared the map. The [marker trial](set-marker.tsv) compared an empty mapped value with a word in that older set.

Run from `core/` with the pinned Lean toolchain, Clang, Clang++ and Rust. Set `BENCH_CPU` to an available CPU in the Linux affinity mask. Build the exporter before running the standalone driver.

```sh
lake build vive nativeC
CC=clang CXX=clang++ RUSTC="$(rustup which --toolchain 1.88.0 rustc)" python3 bench/owned-collections/run.py --out /tmp/vive-owned-collections --cpu "$BENCH_CPU"
```

The [runner](run.py) checks nine counts, including zero, odd counts and the two timed sizes, against an independent [Python model](oracle.py). At the seven smallest counts the Vive reference interpreter must agree as well. A separate glibc build interposes allocation calls; it checks that payload allocations were materialized and that allocations and frees balance. Allocation tracing and language histories are disabled for timing.

The same [C clock](../owned-vector/driver.c) measures eight whole invocations per sample, excluding process startup and I/O. For each of 24 paired blocks the order of the ten workloads is shuffled; every possible C++/Rust/Vive order occurs once per group of six blocks for each workload. Every timed digest is checked. Ratios below one favor Vive; the tables report medians and interquartile ranges of paired ratios, rather than ratios of aggregate medians.

## Check ownership and allocation failures

From `core/`, run `python3 bench/owned-collections/check.py --sanitize`. The [collection probes](conformance.vive) and [colliding set keys](set_probe.vive) check which payload survives a duplicate, replacement, removal or refused growth. The native driver tracks allocation addresses and compares the results with the reference interpreter.

Run `python3 bench/owned-collections/allocation_edges.py` to exercise all six [allocation refusals](allocation_edges.vive) at both `-O0` and `-O3`.

## Results

We measured Core [8d1aa9d](https://github.com/vive-code-lang/vive/tree/8d1aa9de2b8eec96ae1b92e5ccc8ba2e0656610a/core) on an Intel Xeon Platinum 8573C with Linux and glibc 2.39. The October 26 UTC run used CPU 30, Clang 18.1.3, libstdc++ 14 and Rust 1.88.0 (LLVM 20.1.5). Every executable targeted x86-64-v3 at optimization level 3. The runner rebuilt the ordinary timing driver for each entry point. Rebuilding those nine drivers and relinking to the release objects reproduced all nine timed binaries byte-for-byte. [720 samples](timings.tsv) · [allocation counts](allocations.tsv) · [build settings and run interval](environment.json)

Times are median milliseconds per complete invocation. Ratios are medians of the 24 paired Vive/control times with inclusive 25th–75th percentiles. A ratio below one favors Vive.

| Collection | Records | Capacity | Vive ms | C++ ms | Rust ms | Vive/C++ | Vive/Rust |
|---|---:|---|---:|---:|---:|---:|---:|
| Deque | 4,096 | Grow | 0.276 | 0.260 | 0.224 | 1.079 [1.046–1.100] | 1.250 [1.219–1.281] |
| Deque | 65,536 | Grow | 3.953 | 4.057 | 3.755 | 1.004 [0.950–1.026] | 1.081 [1.025–1.119] |
| Map | 4,096 | Grow | 0.727 | 0.907 | 0.590 | 0.796 [0.778–0.804] | 1.232 [1.206–1.254] |
| Map | 65,536 | Grow | 14.510 | 24.915 | 14.463 | 0.583 [0.572–0.595] | 1.009 [0.982–1.037] |
| Map | 4,096 | Reserve | 0.555 | 0.824 | 0.469 | 0.693 [0.670–0.708] | 1.188 [1.159–1.209] |
| Map | 65,536 | Reserve | 12.432 | 21.576 | 12.117 | 0.572 [0.566–0.583] | 1.014 [0.989–1.047] |
| Set | 4,096 | Grow | 0.330 | 0.718 | 0.401 | 0.445 [0.440–0.464] | 0.808 [0.798–0.820] |
| Set | 65,536 | Grow | 7.434 | 18.830 | 8.413 | 0.394 [0.388–0.403] | 0.883 [0.858–0.899] |
| Set | 4,096 | Reserve | 0.313 | 0.650 | 0.289 | 0.485 [0.474–0.492] | 1.092 [1.069–1.119] |
| Set | 65,536 | Reserve | 6.906 | 16.224 | 6.869 | 0.430 [0.412–0.438] | 0.999 [0.981–1.030] |

With ordinary growth, the set took 19% less time than Rust at 4,096 records and 12% less at 65,536. With reserve, it took 9% longer than Rust at 4,096. At 65,536 the median paired ratio was 0.999 (IQR 0.981–1.030) on this ordered trace. The four set cases took 51–61% less time than C++. In a separate CPU60 run with permuted lookups and removals, the 65,536 set/Rust ratios were 1.113 growing and 1.234 reserved. That comparison also differs in CPU and run time.

The previous published set/Rust ratios were 1.545 and 1.448 at 4,096 and 1.288 and 1.259 at 65,536, in grow/reserve order. Those measurements used an earlier compiler and runtime. [Previous release](https://github.com/vive-code-lang/vive/tree/74332d94d3d26194337733773fab809633009783/core/bench/owned-collections) · [Same-runtime comparisons and permuted queries](set-diagnostics/README.md)

## Set allocation and lookup cost

For a fresh allocation comparison, follow the [32- and 512-key runtime study](../../../benchmarks/studies/runtime/README.md#peak-live-bytes-and-payloads). Its report counts successful live resizes separately from new allocations. To audit the larger workloads, use the standalone commands at the end of this section with the objects from your own build. The table below reports the October 26 run at `8d1aa9d`.

The [separate glibc audit](set_heap.py) relinks each timed set object with an [allocation observer](set_heap.c). The observer fills each fresh 16-byte key allocation with 0xff bytes. It reads both words before release, and the checker compares their histogram with the expected key payloads. All three implementations produced the exact expected histogram of 12,289 payloads at 4,096 and 196,609 at 65,536 in both modes. Every allocation was freed. Peak is the sum of requested bytes simultaneously live inside the invocation. Allocator overhead and unused heap pages are outside this measure. [Raw counts, histograms and peaks](set-heap.tsv)

| Records | Capacity | Vive peak bytes | C++ peak bytes | Rust peak bytes |
|---:|---|---:|---:|---:|
| 4,096 | Grow | 267,280 | 237,320 | 364,592 |
| 4,096 | Reserve | 266,256 | 231,416 | 270,368 |
| 65,536 | Grow | 4,276,240 | 3,827,576 | 5,832,752 |
| 65,536 | Reserve | 4,259,856 | 3,684,200 | 4,325,408 |

At 65,536, Vive made 16 backing allocations with growth and two with reserve, in addition to the payloads. Rust made 16 and one. Both benchmark sizes are powers of four, so Vive fills its final dense allocation. If a grow occurs just above a capacity boundary, up to three quarters of the new slots can be vacant, and the old and new stores coexist during rehash.

In the 4,096 reserved trace, Vive executed 4.36 million instructions against Rust's 4.10 million. Callgrind counted 730,737 versus 529,733 writes and simulated 32,931 versus 21,300 L1 read misses and 11,650 versus 3,043 conditional branch misses. The generated Vive lookup takes the candidate key from its slot to compare it and restores it after a miss or membership hit. These counts describe the work done and do not assign elapsed time to an individual cause. [Instruction and cache profiles](profile.tsv)

After running the standalone benchmark, collect a fresh heap report at 4,096 and 65,536 keys from `core/`. The second command profiles instructions and requires Valgrind with Callgrind.

```sh
python3 bench/owned-collections/set_heap.py --bin-dir /tmp/vive-owned-collections --out /tmp/set-heap.tsv
python3 bench/owned-collections/profile.py --bin-dir /tmp/vive-owned-collections --out /tmp/profile.tsv
```
