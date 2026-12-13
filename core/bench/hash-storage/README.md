# Hash-table capacity and clear

A shared map reference reports the number of entries that fit before insertion grows the table. The map uses three quarters of its physical buckets. A shared set reference reports the dense key capacity, including slots reusable after removals. Clear disposes of all residents while retaining the backing. A set also resets its bucket heads, free list and high-water mark. It reuses its separate metadata allocation. A set that already has zero live keys skips the directory scan. [Map](../../std/owned_hash_map.vive) · [Set](../../std/owned_hash_set.vive) · [Sparse cleanup](../../std/sparse_clear.vive)

A zero-reserve construction leaves capacity zero without calling the
allocator. Shrinking an empty table to fit also leaves zero capacity. The
first insertion allocates one bucket store for a map or two stores for a set. If either allocation refuses, the caller recovers its original owners and
can retry. The address checks in `owners.py` cover direct map insertion, a vacant
map entry, set insertion and replacement. The packed lookup checks also exercise
misses and removals against a table with no directory.

The [map client](first_map_owners.vive) recovers the key from a vacant ticket
when the first insertion fails. The [set client](first_set_owners.vive)
recovers its record on either insertion or replacement failure. Both read
the returned owners before retrying.

From the repository root, refuse the map's first backing allocation after
constructing two owners. The result folds the original tags `11` and `22`,
the empty table's capacity and length, and a successful retry into one word.

<!-- vive:run -->
```sh
./vive run core/bench/hash-storage/first_map_owners.vive first_owned_map 11 22 1 1 --deny-allocation 2
```

```json
{"status":"ok","result":522595855}
```

The [client builder](client.py) joins the [fill and removal workers](table.vive.in)
to the selected [word](words.vive.in) or [owner](owners.vive.in) history.
The [resize](../hash-resize/README.md) and [drain](../hash-drain/README.md)
clients reuse those workers with their own observations and entry points.

## Earlier clear qualification

A client cannot call clear with a live shared loan or an element type that requires explicit settlement. GCC 13 and Clang 18 independently passed these checks and the cases below. The native allocator recorded each original payload's allocation attempt, byte size and first word, and checked the paired second word at release. The five Lean facts establish capacity arithmetic, the set's insertion alternatives under its live/free partition, metadata bounds, first-occupied search and the custody of a taken value. The concrete clear loops still rely on the table representation and its disposer. [Functional corpus](check.py) · [Original-owner traces](owners.py) · [Reference facts](Storage.lean)

| Per C compiler | Map | Set |
| --- | ---: | ---: |
| Rust comparisons | 1,200 | 1,200 |
| Native word histories | 1,360 | 1,456 |
| Reference word histories | 37 | 50 |
| Injected backing refusals | 96 | 192 |
| Native owner histories | 203 | 222 |
| Reference owner histories | 24 | 31 |
| Original payload releases observed | 1,289 | 1,724 |
| Injected refusals in owner histories | 55 | 74 |

The word corpus compares length, membership, refill and capacity guarantees against Rust 1.88. Rust may report more room after clearing tombstones. Vive reports its actual insertion threshold, which remains unchanged while the backing is retained. The capacity-boundary cases inspect the concrete Vive capacity separately.

## Performance

The complete call reserves the requested capacity, fills the table, optionally clears and refills it, observes capacity and length, and drops it. The sparse case fills one sixteenth of the requested capacity before clear and refill. The empty case allocates capacity and clears an empty table. The word case stores integers. The owning case uses a separate two-word allocation for each value in the map or each key in the set. Stock Rust uses its default randomized hasher. Vive uses its structural key implementation. These ratios include both hashing and setup. [Vive driver](lifecycle.vive.in) · [Rust driver](clock.rs) · [Allocation controls](measure.py)

At 65,536 reserved entries the table gives median paired Vive/Rust ratios in clock-first and kernel-first link order. A value below one means Vive took less time. Each arm used its own pilot to target the same measurement duration. [All 80 rows](results/hash-ratios.tsv) · [Allocation histories](results/allocations.tsv)

| Lifetime | Map words | Map owners | Set words | Set owners |
| --- | ---: | ---: | ---: | ---: |
| Fill and drop | 0.658 / 0.643 | 1.010 / 1.004 | 0.627 / 0.649 | 0.606 / 0.605 |
| Fill and clear | 0.998 / 1.003 | 0.984 / 0.980 | 0.720 / 0.736 | 0.788 / 0.795 |
| Full clear and refill | 0.831 / 0.833 | 0.958 / 0.965 | 0.661 / 0.679 | 0.533 / 0.532 |
| One-sixteenth full, clear and refill | 0.583 / 0.638 | 0.828 / 0.892 | 0.846 / 0.849 | 0.523 / 0.526 |
| Clear empty reserved table | 0.999 / 0.997 | 24.125 / 16.765 | 12.682 / 12.775 | 20.557 / 20.883 |

At 4,096 entries the empty owning set took 11.75 and 11.78 µs, against 79 ns for Rust in both layouts. The empty word set took 9.27 and 9.16 µs against 81 and 80 ns. Whole-table construction and destruction are part of those differences. At 65,536 entries, the full owning-set clear/refill took 4.85 and 4.88 ms, against 9.14 and 9.17 ms. [Raw process samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/hash-storage/results/hash-samples.jsonl.gz) · [Paired admissions](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/hash-storage/results/hash-groups.jsonl.gz)

The original equal-repeat trial retired incomplete. None of its 59 attempts in the four small empty-set cells had an idle sibling during both subjects. The slower subject ran for approximately 19–22 seconds while the faster ran for about 0.15 seconds. A new 80-cell cohort used the same 16 binaries and per-arm repeat counts. It admitted 640 of 752 pairs with at least 98% CPU/wall and zero sibling ticks. Every paired ratio is calculated after normalizing each subject by its own repetition count. [Protocol](results/hash-protocol.json) · [Source lineage](results/source-lineage.json) · [Qualification](results/qualification.json)

The receiving build at `a9944a03` used the compiler source from public `7bbbf84e`. Both C compilers reran the functional and owner probes. All 60 rebuilt artifacts matched literally, including all 16 original timed executables. The timing data remain from `df1c23a5`. [Receiving and measured sources](results/source-lineage.json)

From `core/`, run `python3 bench/hash-storage/check.py --sanitize` and `python3 bench/hash-storage/owners.py --sanitize` for functional and ownership coverage. Run `python3 bench/hash-storage/measure.py --out PRODUCTS` for native, stock, Reference and allocation controls. Add `--cpu ID` for a new elapsed cohort on an isolated physical core.

Run `python3 bench/hash-storage/replay.py` for the archived repeat counts, admissions and timing table.

The shared `map_is_empty` and `set_is_empty` queries are observed after removal, repeated clear and refill while the table remains owned. On `7fcce6efc` with normal compiler `08a315448`, the map and set matched Rust in 1,200 ordinary histories each. The native allocation tests covered 1,360 map and 1,456 set histories separately in release and fatal sanitizer builds. Reference matched 37 map and 50 set histories. The 16 capacity boundaries and the original resource and loan refusal cases still passed for each table.
