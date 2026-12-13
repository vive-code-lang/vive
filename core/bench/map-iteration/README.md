# HashMap iteration

Use `hash-map-iter-owners-consume-sparse` to time a sparse map through construction and consumption. The case definition includes dense and shared-iteration variants for isolating the effects of density and ownership. [Run a collection comparison](../collections/README.md#measure-a-change) · [Case definition](../../../benchmarks/cases/stdlib/hash/std_hash_iter_owners/case.toml)

A shared scan visits occupied buckets from a caller-held position. Each result borrows the original map, including when a second call returns another pair. The position is an ordinary word and starts at zero for a full traversal. A caller holding a result cannot consume or mutate the map. Physical bucket order can change when the map is edited.

The consuming iterator owns the bucket bank. If the remaining count is zero, it returns immediately. Otherwise it searches the occupancy bytes with `slots.find` and takes the first live bucket. It produces each original key and value once, clears their bucket and leaves later buckets in place. The exact remaining count lets an empty iterator stop immediately even when the reserved table is large. Dropping a disposable iterator destroys its unvisited residents. Values with outstanding protocol obligations require explicit settlement. An empty iterator can release its backing allocation regardless of element disposability. Both forms scan at most the table capacity in a full traversal and allocate nothing. [Checked map source](../../std/owned_hash_map.vive)

The Lean range lemma proves that a sequence of sparse takes returns the original occupied residents in physical order and leaves the visited slots vacant without changing either unvisited region. A separate lemma shows a nonempty unvisited suffix contains an occupied position before its end. Native resource histories check these model properties against allocation tokens and release order. [Storage model](../../Vive/OwnedSlots.lean)

The fixture covers 8,530 histories with independent owned keys and explicitly settled values. It exercises empty and sparse maps, growth and refused allocation, nonzero or exhausted start positions, simultaneous resident borrows, refused early release and repeated exhaustion. Another 326 histories abandon disposable iterators after a partial drain. Each run checks actual allocation tokens and original payloads, including failures between key and value allocation. Three rejected programs cover outstanding obligations, a live borrowed result during consumption, and a result rooted in the wrong map.

```sh
CC=clang python3 bench/map-iteration/check.py
CC=gcc python3 bench/map-iteration/check.py --sanitize
```

The two [trace clients](trace.vive) build distinct keys and keep the successfully inserted prefix after a refusal. `iter_drop` can abandon a partial traversal. `iter_trace` lends two pairs at once, then consumes the table and explicitly settles each pending value. Its physical entry point lets a Core caller read the advanced scan position while the host passes that position by value.

From the repository root, consume two of five pairs and drop the rest. The result is `2`.

```sh
./vive run core/bench/map-iteration/trace.vive iter_drop 5 2
```

## Timed workloads

Two clients build a map of distinct word keys with word values or independently allocated two-word owners. The dense modes request space for the element count and the sparse modes request eight times that capacity. Each scans once through shared resident references or consumes each binding and releases it. All arms multiply the structural value hash by its key plus one and sum the terms modulo 2⁶⁴. This makes the checksum independent of physical visitation order. The custody fixture above separately checks ordered visits against an independent bucket model.

Both clients use [one family](workload.vive) to construct the map. The comparison script replaces the [iterator methods](method.vive) with a [keyed control](keyed.vive) in a temporary directory. The control regenerates the known keys, performs one borrowed lookup or removal per binding, then disposes the table. Rust uses `HashMap::iter` or `into_iter`. C++ reads a range or extracts nodes from `std::unordered_map`. Each uses the same structural hash for keys and inspected payloads.

```sh
python3 bench/map-iteration/measure.py --out /tmp/map-iteration \
  --previous-core /path/to/previous/core --previous-revision <previous-commit> \
  --source-revision <client-commit> --cpu <reserved-cpu>
```

[Full-lifecycle timings](RESULTS.md)
