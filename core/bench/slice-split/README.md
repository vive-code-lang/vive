# Shared predicate splitting

The four constructors follow Rust 1.88 slice `split`, `rsplit`, `splitn`, and `rsplitn`. Vive lets the caller keep predicate state in its own frame. Each probe provides a shared reference to the original element. The caller evaluates its predicate and gives the answer back to the scan. Finishing the scan returns a subslice of the original data and a cursor for the remaining interval. This interface does not accept a first-class Rust-style closure.

Only unbounded cursors support advancing from either end. A bound of zero yields no chunks. A bound of one yields the entire remainder without probing an element. Adjacent separators and separators at either end yield empty chunks in Rust traversal order.

From `core`, run the following with the named tools built and Rust 1.88 selected.

```sh
lake env python3 bench/slice-split/check.py --sanitize
lake env python3 bench/slice-split/held_check.py
lake env python3 bench/slice-split/negative.py
lake env lean bench/slice-split/Split.lean
```

The Rust receiver calls the standard methods with its stateful predicates. The native receiver checks values and call order. A second build records predicate addresses, returned chunk contents, allocations, and destruction of the original residents. The held-borrow client keeps a reference to a mandatory resource and an earlier chunk live through later traversal, including when a later allocation fails. Four rejected clients cover the bounded cursor direction, a probe from another root, private cursor construction, and releasing a borrowed source. The Lean proofs cover cursor progress, separated intervals, and the elements of a returned subrange.
