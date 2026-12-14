# Bounded vector extraction and mutable retention

The [range client](range.vive) selects its operations from `std.vector_retain`. `vector_extract_if` opens the half-open interval `first..end` and returns the original vector on invalid bounds. `vector_retain` opens the whole vector. The caller keeps predicate state in its own frame.

For a read-only predicate, borrow the scan and call `vector_retain_probe`. The reference addresses the original resident. Release that borrow before calling `vector_retain_keep` or `vector_retain_remove`. Removal transfers the original element to the caller.

The [read-only client](../vector-retain/probe.vive) puts the scan loan
and the resident loan in one `using` block. It ends both before answering
the predicate. The [mandatory client](../vector-retain/held.vive) settles
a replacement before the removed resident. Run both from `core`.

```sh
lake env python3 bench/vector-retain/check.py --out /tmp/vive-vector-retain
lake env python3 bench/vector-retain/held_check.py /tmp/vive-retain-held
```

For a mutable predicate, call `vector_retain_visit`. It transfers the element and leaves a mandatory visit holding the vacancy. The caller can mutate or replace the element and call `vector_retain_refill`, or keep the element outside the vector and call `vector_retain_omit`. Finishing a scan returns the original backing, the unchanged prefix, kept elements in order and every unvisited element. A caller that interrupts a predicate after mutation can refill the current element before finishing.

The [typed workloads](cost.vive) export `extract_words` and
`extract_owners`. Pass `n, first, end, action`. Actions 0–3 visit the
selected range. Actions 4–7 retain across the whole vector. The low two
bits select no removals, all removals, even tags or all removals.
Only action 3 stops at the first yield. Action 7 visits the whole
vector, matching [Rust’s mutable retention](cost.rs).

Rust 1.88 supplies `&mut T` to `Vec::extract_if` and `Vec::retain_mut`. Vive gives the caller exclusive ownership of `T` during a mutable visit. The Rust receiver uses both methods directly, checks the backing and payload addresses, and catches an actual predicate unwind. The Vive fixture explicitly settles the interrupted visit. The receiver compares duplicate-valued original owners, range boundaries, early iterator drop, the kept sequence and the order of every release.

Run from `core` with the normal tools built, a selected Rust 1.88 compiler in `RUSTC`, and Clang with its sanitizer runtime in `CC`.

```sh
lake env python3 bench/vector-extract/check.py /tmp/vive-vector-extract "$PWD"
lake env lean bench/vector-extract/Visit.lean
```

The reference laws apply to arbitrary element values. They establish that every authentic visit opens a vacancy for its replacement and that early close preserves the unvisited suffix.
