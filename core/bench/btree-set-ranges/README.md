# Shared ordered-set range workloads

Each implementation inserts the same distinct word keys into a fresh set, alternating the lowest and highest remaining key. It reads the set's size, runs the selected queries, then drops the set. The controls call Rust `BTreeSet::range` and C++ `std::set` directly. [Vive](set_ranges.vive) · [Rust](controls.rs) · [C++](controls.cpp)

| Mode | Queries after construction |
| --- | --- |
| 0 | Read the size and drop the set. |
| 1 | Probe half-open intervals of width one. |
| 2 | Walk intervals of width 16 from the front. |
| 3 | Walk the same intervals, alternating ends. |
| 4 | Walk the entire set once, alternating ends. |
| 5 | Repeat the full alternating walk 16 times. |

Bounded modes issue one query per 16 inserted keys. The starting offsets are permuted deterministically across the tree, and a bound past the end yields only the resident prefix. Every implementation folds each visited key in order. The independent model computes the interval endpoints from the original ranks. Separate allocator runs count allocations and frees for each complete lifecycle. Rust and Vive use their standard tree nodes and C++ uses its standard ordered set.

From `core`, run `python3 bench/btree-set-ranges/measure.py --out /tmp/set-ranges --source-revision "$(git rev-parse HEAD)" --cpu 34 --target-ms 360` on a reserved physical CPU. The common driver balances all six arm orders over 24 blocks at 4,096 and 65,536 keys. For functional checks, run `python3 bench/btree-bounds/range_check.py --set --sanitize`. It compares mixed-ended histories, exhausted iterators, retained keys and allocation failures separately from timing.

## Measured lifecycles

At 65,536 keys on an Intel Xeon Platinum 8573C, the checked set took 8.12 ms for construction and drop. Rust took 4.56 ms. The following results include construction, every query and destruction. They use the native units generated from the checked study source `5e7e57bb`, GCC 13, Rust 1.88 and x86-64-v3. Each ratio is the median of 24 paired blocks. All 864 full samples lasted 258–916 ms, and all 936 clock children including calibration agreed with the independent digest. [Complete results](results/ratios.tsv)

| 65,536 keys | Vive ms | Rust ms | C++ ms | Vive / Rust |
| --- | ---: | ---: | ---: | ---: |
| Construct and drop | 8.12 | 4.56 | 6.99 | 1.788 |
| 4,096 width-one probes | 9.68 | 4.98 | 7.89 | 1.950 |
| Width-16 forward | 10.20 | 5.22 | 9.14 | 1.956 |
| Width-16 alternating | 10.04 | 5.22 | 8.66 | 1.948 |
| One full alternating walk | 8.53 | 4.80 | 7.92 | 1.772 |
| Sixteen full alternating walks | 14.29 | 7.60 | 20.62 | 1.874 |

Subtracting the construction case in each block gives an estimated 500 ns per bounded forward query in Vive and 152 ns in Rust. Comparing sixteen full walks with one gives about 389 µs and 189 µs per additional walk. These are contrasts between complete lifecycle measurements. The separate allocator runs counted two scratch allocations per nonempty range in Vive. Rust's bounded queries reused the tree's storage. The traces measure allocation counts but do not isolate the fraction of the time spent allocating. [Per-block contrasts](results/contrasts.tsv) · [Allocator counts](results/allocations.tsv)
