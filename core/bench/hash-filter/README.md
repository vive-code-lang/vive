# Filtering a hash set

The filtering cursor owns the set and walks its bucket chains. An empty set starts at the end of its directory, even when the caller reserved a large capacity. A probe lends the resident at its original slot. Keeping advances the cursor to that slot’s outgoing link. Taking removes the resident and leaves the cursor at the link now pointing to its successor. Closing the cursor returns the set with all unvisited residents. The caller supplies the predicate and can explicitly settle an extracted owner. [Checked implementation](../../std/owned_hash_set.vive)

Safe Rust 1.88 and Vive ran 876 cases covering full retention, extraction, early close, holes, duplicate insertion and refill. Partial extraction follows each implementation’s own iteration order. A Clang 18 sanitizer observer checked 6,570 original resident addresses and the bucket and free-list links. The 3,915 allocation histories include 8 removals between two surviving neighbors. The Reference interpreter agreed on 40 selected exits. The checker rejected taking a borrowed probe, opening its private slot, and dropping a probe with an unsettled resource. [Checked workload](workload.vive) · [Rust workload](stock.rs) · [Ownership checks](check.py)

With 4,096 keys and room for 4,096 entries, keeping odd keys used 213,045 instructions for words and 495,525 for owning keys. Rust 1.88 used 112,325 and 362,122. With room for 32,768 entries, the same filter used 729,141 and 1,011,621 versus Rust’s 138,357 and 388,008. On an empty set reserved for 32,768 entries, the checked scan used 46 and 52 instructions versus Rust’s 22 and 24. Counts isolate the filter call. Rust uses a fixed `BuildHasherDefault<DefaultHasher>` and a thin `Box<[u64; 2]>` in the owning case. [Vive cost client](cost.vive.in) · [Rust cost client](cost.rs)

## Check the original addresses of retained keys

The observer compares original resident addresses before and after unlinking a key. From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run the probe.

```sh
lake env python3 bench/hash-filter/check.py --issuer "$PWD" --out "$(mktemp -d)/hash-filter"
```
