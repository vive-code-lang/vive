# Hash drains

A drain takes custody of the table until the caller closes or discards the cursor. Each successful step transfers the original key, and for a map its original value. The cursor reports how many residents remain. Early closure disposes of unvisited residents when their types permit it. A client holding mandatory residents must take and settle each one before finishing the empty cursor. An outstanding shared loan prevents opening the cursor. [Map](../../std/owned_hash_map.vive) · [Set](../../std/owned_hash_set.vive)

A recovered map retains its sparse backing. A set also retains its bucket directory. If the set was nonempty on entry, closure resets its directory even when the caller has consumed all keys. A failed directory reset returns custody of the cursor. The caller can retry without exposing a partially reset set. To release the storage, use [`drain_discard`](../../std/map.md#check-consuming-map-iteration). It disposes of unread residents in transfer order and skips the set directory reset.

The Rust 1.88 comparisons cover full, partial and empty histories, remaining length and recovery for refill. Hash iteration order is unspecified. Partial-prefix checks therefore require membership and uniqueness without assuming identical prefixes across implementations. The native allocator records each original payload at release, separately from the returned digest. In the original comparison, GCC 13 and Clang 18 each ran 864 word comparisons against Rust, 1,922 native histories, 73 Reference histories, 8,208 original payload releases and 178 injected refusals. [Stock oracle](stock.rs) · [Native histories](histories.py) · [Client and checker probes](probe.py)

From `core/`, run both sets of histories, including a refused resize
followed by a drain. Choose a fresh output directory for the third command.

```sh
python3 bench/hash-drain/histories.py --sanitize
python3 bench/hash-drain/mixed.py --sanitize
python3 bench/hash-drain/measure.py --out /tmp/hash-drain
```

The [drain worker](read.vive.in) tries an empty-only finish and closes
the returned cursor if unread residents remain. The
[driver](measure.py) checks the four lifetime digests and allocation
histories in both link orders. Add `--cpu N` to collect timings.

## Whole-lifetime measurements

The timed source was `a2324392`, including the published resize implementation. Each process constructs the table, performs the selected operation, checks its result and drops the storage. The two Rust cases use the default randomized hasher. Vive uses its structural hash. The table reports the paired median Vive/Rust ratios with 65,536 requested entries, in clock-first and kernel-first link order.

| Workload | Word map | Owning map | Word set | Owning set |
| --- | ---: | ---: | ---: | ---: |
| fill and drop | 0.677 / 0.675 | 1.012 / 0.992 | 0.605 / 0.602 | 0.603 / 0.607 |
| close without reading | 1.148 / 1.130 | 1.008 / 1.013 | 0.656 / 0.649 | 0.788 / 0.784 |
| read every resident | 1.069 / 1.059 | 1.003 / 1.005 | 0.598 / 0.601 | 0.784 / 0.780 |
| read at most sixteen | 1.144 / 1.149 | 1.010 / 1.016 | 0.654 / 0.647 | 0.780 / 0.785 |
| read half | 1.099 / 1.094 | 1.006 / 1.000 | 0.626 / 0.620 | 0.784 / 0.780 |
| remove even keys, drain and refill | 0.970 / 0.984 | 1.008 / 1.004 | 0.512 / 0.512 | 0.584 / 0.585 |
| drain an empty reserved table | 0.503 / 0.503 | 0.502 / 0.503 | 6.590 / 6.513 | 6.428 / 6.403 |

A full owning map took 4.526 / 4.463 ms in Vive and 4.520 / 4.422 ms in Rust. An empty reserved owning set took 35.43 / 35.18 µs in Vive and 5.51 / 5.50 µs in Rust. This assay includes reserve, insertion, drain and release. It does not determine how much of a difference comes from the iterator alone.

Each of 112 cases retained eight balanced pairs. The replay recovers 896 admitted pairs out of 1,255 attempts, 2,958 original processes and 224 independent cell/arm calibrations. The minimum admitted CPU/wall ratio was 0.98002 and all admitted sibling deltas were zero. Run `python3 bench/hash-drain/replay.py` from `core/`. [Paired results](results/drain-ratios.tsv) · [Replay and source receipt](results/qualification.json)
