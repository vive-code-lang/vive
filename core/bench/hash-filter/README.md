# Filtering a hash set

The filtering cursor owns the set and walks its bucket chains. An empty set starts at the end of its directory, even when the caller reserved a large capacity. A probe lends the resident at its original slot. Keeping advances the cursor to that slot’s outgoing link. Taking removes the resident and leaves the cursor at the link now pointing to its successor. Closing the cursor returns the set with all unvisited residents. The caller supplies the predicate and can explicitly settle an extracted owner. [Checked implementation](../../std/owned_hash_set.vive)

Safe Rust 1.88 and Vive ran 876 cases covering full retention, extraction, early close, holes, duplicate insertion and refill. Partial extraction follows each implementation’s own iteration order. A Clang 18 sanitizer observer checked 6,570 original resident addresses and the bucket and free-list links. The 3,915 allocation histories include 8 removals between two surviving neighbors. The Reference interpreter agreed on 40 selected exits. The checker rejected taking a borrowed probe, opening its private slot, and dropping a probe with an unsettled resource. [Checked workload](workload.vive) · [Rust workload](stock.rs) · [Ownership checks](check.py)

## Run the word and owner clients

The [Vive client](cost.vive) specializes one filter for words and
two-word owners. From the repository root, run

```sh
./vive run core/bench/hash-filter/cost.vive hash_filter_words 17 17 2 1
./vive run core/bench/hash-filter/cost.vive hash_filter_owners 17 17 2 1
```

Both return 2745. The first two arguments give the number of keys
and the requested reserve. Mode 0 keeps every key, 1 removes every
key and 2 removes the even keys. Operation 0 reads the original
borrowed key. Operation 1 reads the extracted key again. Keys
start at zero. Each removed key `k` contributes `33 × (k + 1)` to
the result and each retained key contributes `k + 1`. Operation 2
reports the capacity before filtering.
See [filtering in `std.set`](../../std/map.md#filter-keys-in-place)
for a predicate that returns an owner to its caller.

## Earlier instruction counts

The [archived report](https://github.com/vive-code-lang/vive/blob/e14a1edf678e2342fc93dfb5c19f37f14ded74a7/core/bench/hash-filter/README.md)
used a generated cost client. Its counts cover the filter call alone.

With 4,096 keys and room for 4,096 entries, keeping odd keys used 213,045 instructions for words and 495,525 for owning keys. Rust 1.88 used 112,325 and 362,122. With room for 32,768 entries, the same filter used 729,141 and 1,011,621 versus Rust’s 138,357 and 388,008. On an empty set reserved for 32,768 entries, the checked scan used 46 and 52 instructions versus Rust’s 22 and 24. Rust uses a fixed `BuildHasherDefault<DefaultHasher>` and a thin `Box<[u64; 2]>` in the owning case. [Original Vive template](https://github.com/vive-code-lang/vive/blob/e14a1edf678e2342fc93dfb5c19f37f14ded74a7/core/bench/hash-filter/cost.vive.in) · [Rust cost client](cost.rs)

## Check the original addresses of retained keys

The observer compares original resident addresses before and after unlinking a key. From `core/`, follow the [collection setup](../collections/README.md#check-the-operation) and run the probe.

```sh
lake env python3 bench/hash-filter/check.py --issuer "$PWD" --out "$(mktemp -d)/hash-filter"
```
