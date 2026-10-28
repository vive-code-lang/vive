# Hash drains

A drain takes custody of the table until the caller closes the cursor. Each successful step transfers the original key, and for a map its original value. The cursor reports how many residents remain. Early closure disposes of unvisited residents when their types permit it. A client holding mandatory map values must take and settle each value before finishing the empty cursor. An outstanding shared loan prevents opening the cursor. [Map](../../std/owned_hash_map.vive) · [Set](../../std/owned_hash_set.vive)

A recovered map retains its sparse backing. A set also retains its bucket directory. If the set was nonempty on entry, closure resets its directory even when the caller has consumed all keys. A failed directory reset returns custody of the cursor. The caller can retry without exposing a partially reset set.

The Rust 1.88 comparisons cover full, partial and empty histories, remaining length and recovery for refill. Hash iteration order is unspecified. Partial-prefix checks therefore require membership and uniqueness without assuming identical prefixes across implementations. The native allocator records each original payload at release, separately from the returned digest. Each of GCC 13 and Clang 18 ran 864 word comparisons against Rust, 1,922 native histories, 73 Reference histories, 8,208 original payload releases and 178 injected refusals. [Stock oracle](stock.rs) · [Native histories](histories.py) · [Client and checker probes](probe.py)

From a built Core checkout, run `python3 bench/hash-drain/histories.py --sanitize` for the native, stock and Reference histories. The lifecycle assay has separate allocation and digest controls for the word and owning-key/value cases. [Lifecycle assay](measure.py)
