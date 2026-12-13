# Deque retention

The filter visits original residents in logical order, including across the end of the backing array. A shared probe lends one resident. Keeping it advances without moving it until the first removal creates a gap. A mutable visit transfers the original to the caller, who may return it, supply a replacement, or settle it. Closing the cursor compacts the remaining suffix and returns the original allocation. The cursor and an outstanding mutable visit have no implicit disposer. [Library implementation](../../std/owned_deque.vive)

The [word](word.vive) and [mandatory owner](owner.vive) clients instantiate the same
[operation](trace.vive). They share the [ring setup and disposal](items.vive)
with range drain. The owner stores its tag in a separate allocation.

On the `153b85b3` compiler, 3,840 Rust 1.88 cases agreed on visit order, final values and survivor order. The native observer exercised 4,008 word histories and 4,840 owner histories, including 160 refused replacements. It identified original payload allocations and checked 33,808 releases. Rust and Vive released the same owners exactly once. Their destruction order differed in 880 Rust cases because the Vive caller explicitly settles a removed value. Closing early in Vive preserves the suffix without further predicate calls. The Rust control returns true for the suffix after the same cutoff. [Rust oracle](stock.rs) · [Native observer](host.c) · [Ring and ownership proofs](Retain.lean)

At 65,536 words, keeping every resident took 1,900,594 instructions in Vive, 1,101,896 in Clang++ and 1,507,363 in Rust. Alternating removals took 2,457,645, 1,923,051 and 2,523,161 respectively. The operation was measured separately from construction and final destruction. Rust calls `VecDeque::retain` and `retain_mut`. Clang++ uses `std::erase_if` for read-only predicates and a stable iterator compaction followed by `std::deque::erase` for mutable predicates. [All instruction counts](results/retain.tsv) · [Native Rust comparison](cost.rs) · [Clang++ comparison](cost.cpp)

From `core/`, build `vive` and `nativeC` with `lake build vive nativeC`. Set `RUSTC` to Rust 1.88 and `CC` to a compiler with AddressSanitizer and UndefinedBehaviorSanitizer. The history check compares Rust, Reference and generated C. The [instruction comparison](../deque_regions.py) also needs Clang 18, Clang++ 18 and Callgrind. It outlines the same operation in each arm and checks the count against its call in the full lifecycle.

```sh
out=$(mktemp -d)
python3 bench/deque-filter/check.py "$PWD" "$out/history"
lake env lean bench/deque-filter/Retain.lean
python3 bench/deque-filter/cost.py "$PWD" "$out/instructions"
```

## Exact capacities

The current client starts with `deque_reserve_exact`. The observer checks
the address of every probe modulo the actual capacity, including when an
odd-sized ring wraps. The scanner reads the capacity from its backing
storage. Until the first removal it advances both positions together.
If they still coincide at close, there is nothing to move.

The [checked retention proof](../../../proofs/lean/ViveProofs/Libraries/Authored/DequeFilter/Family.lean)
connects all seven workers on a valid ring. It covers a keep, removal
or replacement at each visited index and close after any prefix. It
recovers the original capacity and head, exactly the kept residents in
order and then every unvisited original. The proof models the calls at
fixed memory and policy. It leaves the caller’s predicate, allocation
and disposal of transferred owners to the client. The native observer
and Rust replay above check these effects separately.

An earlier GCC replay at `6110b259` failed the original-address check.
Both the rounded and exact clients passed on GCC 13.3 in the 2026-12-13
replay. The exact client covered 576 word and 603 owner histories
wrapped at odd capacities. Use the
[collection setup](../collections/README.md#check-the-operation)
and the commands above to replay the current client.
