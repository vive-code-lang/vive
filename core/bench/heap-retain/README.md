# Heap retain

`heap_retain` takes custody of a heap and visits its original cells from back to front. The caller borrows each resident, evaluates its predicate, and chooses to keep, remove or discard it. Removal transfers the original value. Discard requires an implicit disposer. Closing the cursor returns the heap and keeps every unvisited resident. It rebuilds heap order if a surviving cell moved.

The [resource example](held.vive) removes a `Duty` and closes early. Its [caller](../heap-storage/held.vive) keeps that item live across reuse of the heap and settles it even if the second insertion refuses.

Rust 1.88 leaves predicate order unspecified. Its implementation visits the entering backing sequence from front to back. A stateful predicate or an early stop can therefore select different residents in the two implementations. The tests compare each result against its observed visit order. For a complete order-independent predicate they also compare the popped survivor sequence directly with Rust.

On the W35 compiler, GCC 13 and Clang 18 each ran 468 Rust histories, 497 unmodified native histories and 497 instrumented histories. The instrumented receiver checked 2,639 original predicate slots and the number of releases before each subsequent predicate. It also checked 26 allocation refusals. The reference interpreter ran 50 selected histories. Another 45 native and 45 reference histories per compiler kept a removed mandatory value live across closure and reuse of the heap. Four rejected clients cover cursor disposal, forged construction, mandatory discard and removal during a live predicate borrow.

From a built Core checkout with Rust 1.88 selected, run these commands.

```sh
lake env python3 bench/heap-retain/check.py --sanitize
lake env python3 bench/heap-retain/held_check.py
lake env python3 bench/heap-retain/negative.py
```

The [predicate probe](probe.vive) checks which original items the heap visits. To check the [word and owner lifecycles](workload.vive) against Rust and the allocation counts, run `python3 bench/heap-retain/measure.py --out /tmp/vive-heap-retain` from `core/`. Add `--cpu CPU` to time them on a selected core.
