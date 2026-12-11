# Bounded occupied-slot search

`slots.find dst cells start limit` returns the first occupied slot at or after `start` and strictly below both `limit` and the storage capacity. It returns the original `limit` when the interval has no occupied slot. It reads an owner or a shared view without borrowing or moving an element. The destination may also hold either input bound. An element access still goes through `slots.borrow`. [Reference semantics and first-hit theorem](../../Vive/Core/IndexedBuffer.lean) · [Native helper](../../runtime/vive_views.h)

The native exporter reserves `vv_slots_find` and rejects a trusted provider of that exact name before emitting C. Other `vv_` provider names follow normal foreign-symbol checks.

The map reader searches the occupancy bytes of its bucket array. The set keeps a separate insertion arena bounded by its highest used slot. Applying the search to that compact arena regressed the large dense workload, so the set keeps its existing scalar scan.

## Correctness

`lake env lean --run bench/slot-search/Reference.lean` checked 4,608 interpreted searches. Under both GCC 13 and Clang 18, `python3 bench/slot-search/check.py --sanitize` checked 21,888 guard-page searches and 27,648 exported cases, including aliased destination/start/limit, empty storage, missing hits and integer boundary values. The collection suites also compare all returned rows and lengths with Rust and compare resource, allocator and disposal traces. The first-hit theorem concerns the reference operation. The generated implementation is checked separately against the same specification. [Guard-page cases](edges.c) · [Compiled cases](probe.vive) · [Shared iterator checks](../shared-iteration/check.py)

## Matched timing

One GCC 13/Rust 1.88 executable links the previous and proposed map/set code plus Rust's standard library. Both Vive arms use the same compiler and the same Rust driver. Cases cover 64, 4,096 and 65,536 initial entries, two layouts, and 0, 1 or 16 complete passes. The sparse case reserves eight times the initial count and removes three quarters of the entries. The clock includes construction, edits, iteration and disposal. `before` and `typed` use checked iterators while `before_raw` and `raw` use their respective bucket cursors.

All 180 preflight results matched. The study ran 540 pilot samples and 1,800 timed samples on F89 CPU 34 with its sibling unused. All timed samples lasted 233–673 ms. Ratios below are medians of paired whole-lifecycle times across ten balanced blocks. `after / before` below one means the proposed version was faster.

| Collection, 16 passes | Initial entries | Layout | After / before | After / Rust |
| --- | ---: | --- | ---: | ---: |
| Map | 4,096 | Dense | 0.213 | 1.364 |
| Map | 4,096 | Sparse | 0.100 | 1.598 |
| Map | 65,536 | Dense | 0.591 | 2.681 |
| Map | 65,536 | Sparse | 0.250 | 1.376 |
| Set | 65,536 | Dense | 1.095 | 1.845 |
| Set | 65,536 | Sparse | 0.934 | 0.621 |

The performance run used F89 comparison source `643de351` over the F89 baseline `9f789128`. Its set arm was experimental. To reproduce the selected public map improvement, use the parent public Core directory as the baseline. The selected public set uses its original scan in both arms. `measure.py --before-core /path/to/old/core --out /path/to/study` builds and checks the executable. Run `measure.py --out /path/to/study --cpu CPU` on the reserved CPU to time it. [Full ratios and quartiles](results/ratios.tsv)


The matched C++ workload preserves reserve policy, key hash and disposal boundaries. [C++ and per-pass results](CPP.md)

The typed map iterator reads each occupancy group once. [Checked grouped traversal and native comparison](MASK.md)
