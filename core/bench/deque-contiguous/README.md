# Contiguous deque storage

The [deque probe](contiguous.vive) records both run lengths and the capacity
before and after conversion. It drains each mandatory ticket in logical order.
The [sparse probe](occupied.vive) records the full table, including holes,
after an accepted or refused rotation. The [word benchmark](measure.vive)
shares its fill and drain with [indexed removal](../deque-swap/workload.vive).

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation)
and run both probes. The instruction comparison also needs Clang 18 and Valgrind.

```sh
out=$(mktemp -d)
python3 bench/deque-contiguous/check.py "$PWD" "$out/deque"
python3 bench/deque-contiguous/check_ranges.py "$PWD" "$out/sparse"
CC=clang-18 python3 bench/deque-contiguous/profile.py "$PWD" "$out/conversion"
```

`deque_make_contiguous` rearranges a deque in place. It keeps the capacity, logical order and every resident, including elements with a settlement duty. Afterwards the first run returned by `deque_runs` contains every element and the second is empty. Rust returns a mutable slice directly. Vive callers borrow the deque again to inspect its new run. [Deque implementation](../../std/owned_deque.vive) · [Rust parity row](../deque-transfer/results/rust-vecdeque-1.88.tsv)

The library leaves an already contiguous ring where it is. If the gap fits one wrapped run, it moves the runs directly into their final positions. For denser rings it closes the gap, then rotates two occupied runs within the same backing. `slots.rotate` checks the ordered bounds, capacity and full occupancy before it writes. Its Reference rule preserves the allocator and every slot on refusal. A second Lean theorem proves that successful rotation permutes the complete table. Native code exchanges byte blocks and never asks the allocator for scratch storage. [Reference proof](Rotate.lean) · [Native implementation](../../runtime/vive_slots.h)

The Clang and fatal ASan/UBSan receivers, Rust 1.88 and selected Reference cases checked 4,704 deque histories with 83,340 original owners. They covered 111 setup denials and 18 runs with the next allocation denied. All 60 selected Reference traces agreed. The direct sparse primitive accepted 858 ranges and rejected 24,064, comparing the entire table and the release of 70,236 original owners. It also passed 147 Reference traces. [Deque receiver](check.py) · [Sparse receiver](check_ranges.py)

The following counts cover only the conversion on a 65,536-slot backing. Input construction and the final observation run outside the marked region. The prior Vive column comes from the earlier same-compiler comparison of the scalar and bulk implementations. Its raw per-process files were lost when the first host was replaced. The selected Vive and Rust columns were rerun on the replacement host. All 21 size/shape digests matched. These are Callgrind guest instructions. [Measurement driver](profile.py)

| Ring geometry | Prior Vive | Selected Vive | Rust 1.88 |
| --- | ---: | ---: | ---: |
| Already contiguous | 14 | 15 | 22 |
| Shift low run first | 136,040 | 136,043 | 96,300 |
| Shift high run first | 450,188 | 450,189 | 393,225 |
| Rotate away from zero | 1,366,675 | 117,219 | 80,054 |
| Rotate at zero | 1,551,816 | 302,362 | 264,337 |
| Full, equal halves | 1,576,286 | 60,026 | 45,163 |
| Full, coprime split | 1,510,752 | 322,246 | 471,232 |
