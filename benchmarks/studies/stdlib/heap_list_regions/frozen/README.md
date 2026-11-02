# Frozen heap and linked-list comparisons

Both studies use the original eight input histories and compare the pre-unification compiler at `b5df8260c`, the post-unification compiler at `c6014b6e7`, Clang++ 18 and Rust 1.88.0. On Linux, the default checks every input and measures one representative input with Callgrind. The heap default uses 127 owning elements and cloned, mixed-direction cursors. The list default clears 255 owners after alternating removals and refill. [Measured results](../../../../results/2026-11-02-history/heap-list-frozen.md)

```sh
./benchmarks/bench study stdlib-heap-iterator-frozen
./benchmarks/bench study stdlib-linked-list-clear-frozen
./benchmarks/bench study stdlib-heap-iterator-frozen --full
./benchmarks/bench study stdlib-linked-list-clear-frozen --full --events elapsed --blocks 16
./benchmarks/bench study stdlib-linked-list-clear-frozen --events owners --artifacts /tmp/list-owners
```

A fresh build needs the pinned Git revisions, Lean 4.19, Clang 18, Rust 1.88.0 and Valgrind. Use `--repo`, `--lake` and `--rustc` to select the checkout and installed toolchains. `--cache DIR` retains both frozen issuer builds and all subjects. To reuse nativeC executables and matching runtime headers from the two specified revisions, supply `--issuer before=/path/to/before/core --issuer after=/path/to/after/core`. `--case NAME` measures one original input. `--artifacts DIR` retains the returned frames, ownership ledgers, Callgrind dumps or paired child outputs. For elapsed comparisons, choose an allowed physical core with `--cpu`, name its SMT sibling with `--sibling`, and change the balanced order with `--seed`.

## Operation boundaries

The heap starts empty, reserves for the given population and pushes two-word owners. It selects the requested prefix through front, back and cloned heap iterators, returns the selected owner tag and remaining length, then destroys the heap. All of this is inside the mark. The C++ control uses `std::push_heap` and compares first words. Rust's `BinaryHeap<Box<[u64]>>` and Core order full owners. Every first word is distinct in these original histories and fixes the second word. All 1,068 prefix results are checked against Rust's independent pointer and remaining-length oracle. The untimed allocation observer also verifies that every original two-word allocation is released exactly once.

The list prepares the same resident owners, optional holes and refill order in all four implementations. Only `clear` is timed. The verifier checks every removed owner, then every release during clear in logical order, along with the original checksum and final empty state. Core retains its link and owner arenas until the operation finishes. Rust's `LinkedList` and Clang++'s `std::list` also release an allocated node for each payload during clear.

The heap elapsed client uses one timer around a batch of checked calls and accumulates each returned frame. The list client sums the intervals measured inside each clear. Both clients warm the selected input before starting the clock.

For a loader control, prefix either instruction command with `LD_BIND_NOW=1`. For the empty heap, `--guard-empty-release` applies a one-line runtime control to the post-unification build. `--empty-heap-return` instead reissues a checked source that returns the empty frame before constructing the iterator. Each control checks the full ownership and prefix histories before measurement. Use `--events elapsed --full` with either control to see its cost on populated inputs.

The historical selectors retain the original issuer and source treatments, marked results and independent witnesses. [Original heap and list studies](../README.md)
