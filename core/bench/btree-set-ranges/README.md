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
