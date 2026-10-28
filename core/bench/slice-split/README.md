# Shared predicate splitting

The four constructors follow Rust 1.88 slice `split`, `rsplit`, `splitn`, and `rsplitn`. Vive lets the caller keep predicate state in its own frame. Each probe provides a shared reference to the original element. The caller evaluates its predicate and gives the answer back to the scan. Finishing the scan returns a subslice of the original data and a cursor for the remaining interval. This interface does not accept a first-class Rust-style closure.

Only unbounded cursors support advancing from either end. A bound of zero yields no chunks. A bound of one yields the entire remainder without probing an element. Adjacent separators and separators at either end yield empty chunks in Rust traversal order.

For a fixed equality separator, keep a shared reference to the key and call `slice_split_next_equal`. Each call advances the existing cursor and returns an original subslice. Unbounded cursors also support `slice_split_next_back_equal`. The separator may live outside the source. A bounded final part returns the whole remainder without comparing its elements.

The [equality receiver](equality/check.py) compares the exact order of key comparisons and the source offsets of returned subslices against Rust. It covers independent owner keys, duplicate runs, empty slices, mixed directions, early stop and allocation refusal. Run it from `core` with `lake env python3 bench/slice-split/equality/check.py /tmp/vive-split-equality "$PWD"`.

From `core`, run the following with the named tools built and Rust 1.88 selected.

```sh
lake env python3 bench/slice-split/check.py --sanitize
lake env python3 bench/slice-split/held_check.py
lake env python3 bench/slice-split/negative.py
lake env lean bench/slice-split/Split.lean
```

The Rust receiver calls the standard methods with its stateful predicates. The native receiver checks values and call order. A second build records predicate addresses, returned chunk contents, allocations, and destruction of the original residents. The held-borrow client keeps a reference to a mandatory resource and an earlier chunk live through later traversal, including when a later allocation fails. Four rejected clients cover the bounded cursor direction, a probe from another root, private cursor construction, and releasing a borrowed source. The Lean proofs cover cursor progress, separated intervals, and the elements of a returned subrange.
