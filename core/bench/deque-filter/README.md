# Deque retention

The filter visits original residents in logical order, including across the end of the backing array. A shared probe lends one resident. Keeping it advances without moving it until the first removal creates a gap. A mutable visit transfers the original to the caller, who may return it, supply a replacement, or settle it. Closing the cursor compacts the remaining suffix and returns the original allocation. The cursor and an outstanding mutable visit have no implicit disposer. [Library implementation](../../std/owned_deque.vive)

On the `153b85b3` compiler, 3,840 Rust 1.88 cases agreed on visit order, final values and survivor order. The native observer exercised 4,008 word histories and 4,840 owner histories, including 160 refused replacements. It identified original payload allocations and checked 33,808 releases. Rust and Vive released the same owners exactly once. Their destruction order differed in 880 Rust cases because the Vive caller explicitly settles a removed value. Closing early in Vive preserves the suffix without further predicate calls. The Rust control returns true for the suffix after the same cutoff. [Rust oracle](stock.rs) · [Native observer](host.c) · [Ring and ownership proofs](Retain.lean)

At 65,536 words, keeping every resident took 1,900,594 instructions in Vive, 1,101,896 in Clang++ and 1,507,363 in Rust. Alternating removals took 2,457,645, 1,923,051 and 2,523,161 respectively. The operation was measured separately from construction and final destruction. Rust calls `VecDeque::retain` and `retain_mut`. Clang++ uses `std::erase_if` for read-only predicates and a stable iterator compaction followed by `std::deque::erase` for mutable predicates. [All instruction counts](results/retain.tsv) · [Native Rust comparison](cost.rs) · [Clang++ comparison](cost.cpp)

Run from `core` with Rust 1.88, Clang with the sanitizer runtime, and `LEAN_PATH` set to the built issuer's Lean libraries. `python3 bench/deque-filter/check.py ISSUER OUT` runs the Rust and native histories. `lean bench/deque-filter/Retain.lean` checks physical-slot separation and actual Reference transfers. Run `python3 bench/deque-filter/cost.py ISSUER OUT` for the three native instruction comparisons.

## Replaying the original observer

The history above used compiler `153b85b3`. Replaying with Core `6110b259` and GCC on Linux stops in the instrumentation. The observer fails its address comparison between the original backing slot and the probed cell in `host.c`. Use the recorded compiler for the historical trace. To investigate the difference, follow the [collection setup](../collections/README.md#check-the-operation) from `core/` and run the probe through Lake.

```sh
lake env python3 bench/deque-filter/check.py "$PWD" "$(mktemp -d)/filtered-deque"
```
