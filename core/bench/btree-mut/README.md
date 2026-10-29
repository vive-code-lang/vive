# Mutable ordered map traversal

The checked client opens a full, value-only or bounded map iterator, alternates ends, edits the original two-word payloads and closes at a selected prefix. It records the visit keys and every final key and payload. The Rust 1.88 client uses `BTreeMap::iter_mut`, `values_mut` and `range_mut`. It exercises reversed or doubly excluded bounds on both empty and populated trees. [Vive client](history.vive) · [Rust client](stock.rs)

On source `319d4672` with compiler `36fcf7a4`, the optimized native and fatal sanitizer builds agreed with Rust in 3,911 histories, including 3,071 bounded scans. The allocator observed 185,580 final resident identities. All 72 failures while opening a scan returned the complete original map. Another 804 failures occurred during setup. The reference interpreter matched 131 complete frames, including the untouched suffix of the host output. Five rejected clients exercise a missing return, double advance, a live key loan, generic mode separation and private fields. [Qualification](check.py) · [Reference replay](Reference.lean)

From `core/`, run `python3 bench/btree-mut/check.py --out /tmp/vive-btree-mut` after building Vive. Set `CC` to Clang with AddressSanitizer and UndefinedBehaviorSanitizer and `RUSTC` to Rust 1.88. Use `--issuer path/to/core` to replay with another built compiler and its runtime.
