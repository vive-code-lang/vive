# Hash-set traversal and lazy algebra

`set_cursor` takes ownership of a set. `set_cursor_next` scans occupied arena slots and returns a visit exposing `read key`. Closing a visit restores the original resident, and closing the cursor returns the set. Repeated calls after exhaustion keep returning the empty result. No iterator operation allocates. The scan takes O(t) for a full traversal, where t is the highest slot reached by insertion. Holes left by deletion are skipped.

`set_union`, `set_intersection`, `set_difference` and `set_symmetric_difference` take two sets and construct a lazy iterator. Each `set_algebra_next` returns a visit. Borrow `item` and then its `key` to read the resident. Close the visit with `set_algebra_visit_close` before advancing. `set_algebra_close` returns both original sets in argument order, including on an early close. Union and intersection use the left representative for equal keys. Results can be visited in any order. `set_is_subset`, `set_is_superset` and `set_is_disjoint` borrow both sets and permit live resident views. [Checked source](../../std/owned_hash_set.vive)

The [test program](trace.vive) and [timed workload](algebra_owners.vive) share [key construction and operation selection](residents.vive). The native suite tests 23,696 histories. It compares all five-bit set pairs with Python’s set operations, verifies the candidate keys and both recovered sets, and closes at zero, one, three or all emitted keys. Separate cases cover failed construction, reused arena holes, repeated exhaustion and independently allocated equal keys. The allocator tracks original addresses through both sets. Dedicated probes dispose an open visit to observe which equal owner was selected. The checker rejects using the moved set, closing a borrowed visit and projecting its private slot. Sixty-six cases also run through the reference interpreter.

```sh
CC=clang python3 bench/set-algebra/check.py
CC=gcc python3 bench/set-algebra/check.py --sanitize
```

## Native controls

The release workload constructs two pre-reserved hash sets of independent two-word keys, traverses one lazy operation, reads every result and destroys both inputs. Seven eighths or one eighth of the keys overlap. Insertion order is permuted. Rust uses its borrowing `HashSet` set operations. C++ traverses `std::unordered_set` and probes the other input. Each program hashes the same length and unsigned words into the same deterministic hash. The digest includes count, sum and XOR so the arms can iterate in their native orders. The allocation audits require two separately allocated input keys for every common rank. [Vive](algebra_owners.vive) · [Rust](controls.rs) · [C++](controls.cpp)

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/set-algebra/measure.py \
  --out /tmp/vive-set-algebra --source-revision "$(git rev-parse HEAD)" --cpu 30
```
