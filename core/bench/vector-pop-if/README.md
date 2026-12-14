# Conditional tail removal

The [tail client](trace.vive) selects `vector_pop_if` and its two continuations from `std.vector_pop_if`. An empty vector is returned immediately. Otherwise the caller receives the original tail and a mandatory decision that holds the original backing. Mutate the tail in the caller's frame, then call `vector_pop_if_keep` to restore it or `vector_pop_if_remove` to recover the vector and retain the popped value. The freed slot always has room for a replacement. The owning tail can outlive reuse of the vector.

Rust 1.88 calls an `FnOnce(&mut T)` on the resident tail. Vive transfers exclusive ownership of `T` for the decision. The Rust receiver exercises mutation, false and true answers, genuine predicate unwind, and holding a popped payload across a refill. The Vive client explicitly restores an interrupted tail. [Rust 1.88 source](https://github.com/rust-lang/rust/blob/1.88.0/library/alloc/src/vec/mod.rs#L2467-L2485)

In [the typed client](trace.vive), `decide` restores a changed tail
when the caller interrupts the predicate. The [mandatory client](held.vive)
keeps its settlement handler active until refill finishes. The [word and
owner workloads](cost.vive) expose `pop_words` and `pop_owners` for
one decision and a reverse fold, matching the [Rust workload](cost.rs).

Run from `core` with the compiler built, Rust 1.88 selected in `RUSTC` and sanitizer-capable Clang in `CC`.

```sh
lake env python3 bench/vector-pop-if/check.py /tmp/vive-pop-if "$PWD"
lake env python3 bench/vector-pop-if/held_check.py /tmp/vive-pop-if-held "$PWD"
lake env lean bench/vector-pop-if/Pop.lean
```

The mandatory client moves a value requiring explicit settlement through both decisions, refills the recovered vector and then settles the original value. The three reference theorems concern actual `take` and `put` operations on a vector with valid capacity. They show the empty refusal, transfer of the original last element and restoration of a replacement with unchanged allocation state.
