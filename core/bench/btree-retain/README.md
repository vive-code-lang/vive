# Ordered retain

Use `btree-retain-region-map-half` for the elapsed time of a traversal that removes half the entries. The map is initialized before the clock starts. Check which owners survive with the local oracle below. [Run a collection comparison](../collections/README.md#measure-a-change) · [Case definition](../../../benchmarks/cases/stdlib/ordered/std_btree_retain_region/case.toml)

The [timed caller](../../../benchmarks/cases/stdlib/ordered/std_btree_retain_region/retain.vive) supplies a clock to the same [map and set workers](cost.vive) used for the untimed digests. They start the clock just before the walk and stop it once the walk restores the tree. Insertion and draining the survivors happen outside that interval.

Inspect the timed caller's optimization proof from the repository root.

```sh
./vive coverage benchmarks/cases/stdlib/ordered/std_btree_retain_region/retain.vive retain_region
```

For typed inputs, `optimizedGraph` relates completed serial Reference runs
before and after optimization. It allows arbitrary clock replies under the
same run policy and provider relation. Timing still relies on the native
toolchain and host clock.

Run `python3 bench/btree-retain/check.py "$PWD" "$(mktemp -d)/btree-retain"` from `core/` after the [collection setup](../collections/README.md#check-the-operation) to compare retained map and set contents with the ownership oracle. For owning elements, select `check_held.py` with the same arguments. Append `set` for an owning set. Use a fresh output directory each time.

The [word client](words.vive) records each visit, removal and drain. The [owning client](held.vive) also tracks the payload of each original key and value. If a visit fails, its handler restores the pending entry before closing the scan. After removal, `report_map` releases the key before the value even when the output buffer fills up.

A map visit borrows the resident key and gives the caller custody of the value. Keeping the visit restores the caller's value at the original arena slot. Removing it transfers the original key to the caller, who already holds the value. A set visit exposes just its key. Closing a walk commits earlier removals and preserves the current entry and unvisited suffix. A caller that stops during a predicate first keeps its pending visit. Opening the walk can refuse its path allocation and return the original collection.

The library walks the original node index in ascending order. It threads surviving handles through the map's existing link array. After a removal it packs those handles into the existing node array in one pass. Keys and values remain in their arena slots throughout the repack. No key comparison, payload copy or allocation occurs during the rebuild. Five Lean lemmas cover child sizes, fanout and available node storage. [Map and index](../../std/btree.vive) · [Set wrapper](../../std/btree_set.vive) · [Packing proofs](Shape.lean)

The Rust 1.88 map and set oracles each ran 957 histories with three insertion orders, 585 caught predicate panics and 89,895 removals. The map checked 256,725 lookups after retention. Both suites inserted new entries, alternated draining from the two ends, and compared 145 real allocation refusals and 51 Reference traces. Packed survivor counts crossed boundaries at 9/10/11, 99/100/101 and 999/1,000/1,001 entries. The source was issued with compiler `1edbd3ab`. [Word histories](check.py) · [Rust map and set](stock.rs)

The owning suite on `3c4e3b79` compares complete event tapes and the release identity, final contents and release order of boxed keys and values. Its 504 successful histories include 306 caught predicate panics, 2,844 removals and 23,868 original releases. Native Clang release and fatal address, undefined-behavior and leak sanitizer runs agreed on every trace. An additional 559 real native allocation denials cover construction, cursor acquisition and post-retention insertion. The Rust oracle models each corresponding caller-visible interruption. The reference machine reproduced 114 traces. Both check and native export rejected discarding an unsettled item and removing a visit with a live key loan. [Owning caller](held.vive) · [Boxed Rust oracle](held.rs) · [Replay](check_held.py)

Set retention at `20d3d2da` borrows keys directly from their arena slots. In 504 owning set histories, the stock and native implementations agreed on 306 interrupted walks, 2,844 removals and 11,934 releases. There were 328 native allocation denials and 86 Reference replays. The corresponding map and set word histories exercise the same library. [Owning set and map oracle](held.rs) · [Native replay](check_held.py)

On an Intel Xeon Platinum 8573C, retaining all 65,536 map entries took 460–462 µs, versus 147–148 µs for Rust 1.88. Removing every entry took 456–460 µs, versus 1,527–1,541 µs for Rust. Keeping every set key in its original slot reduced the Vive keep-all time from 450 µs to 420–431 µs. Rust took 102–114 µs. Removing all set entries took 474–478 µs in Vive versus 1,267–1,295 µs in Rust. Each range gives the two executable layouts. Construction and survivor drain were outside the measured region. The retained implementation still spends substantially more on visiting entries when few are removed.

The timing table includes all 84 cells against the original Vive implementation (`beb70959`), Rust and Clang++. Every cell had eight accepted paired observations. The dedicated worker admitted 672 of 672 pairs across 1,742 fresh subjects, with a minimum CPU-to-wall ratio of 0.9924 and zero ticks on the parked sibling. The generated Vive products came from source `20d3d2da`, issued by compiler `1edbd3ab`. The instruction counts come from those same source products. [Paired elapsed times](results/elapsed.tsv) · [Inclusive instructions](results/instructions.tsv) · [Regions and controls](perf.py)
