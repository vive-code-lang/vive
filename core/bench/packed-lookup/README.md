# Borrowed byte keys

An owned `PackedBytes` key can be looked up with a byte view. The caller can pass a window of a larger input, including an empty window at its end. The map returns either both the original resident key and value or just the value. The set returns its resident key. All returned references borrow the collection.

The borrowed hash folds the owner’s word count, the big-endian words with a zero-padded tail, and the exact byte count, then applies the structural hash finalizer once. Equality checks byte length and every packed word. Distinct keys that share a bucket or a full hash are compared by contents.

The native suite checks valid and invalid windows, empty keys, prefixes differing only in trailing zeros, lengths across aligned and unaligned word boundaries, duplicates, growth, misses and three distinct keys with the same complete hash. Hits overwrite the mutable input before reading either resident reference. The independent allocator model counts every allocation made while building the collection. Lookup succeeds when the allocator would deny its next request, and the caller cannot drop a map while a result reference is live.

From `core/`, run the independent Python oracle, native allocator and Lean interpreter.

```sh
CC=gcc python3 bench/packed-lookup/check.py --sanitize
```

## Native lifecycles

The four arms reserve a table, build it with the same `n` distinct owned byte keys, issue `n` permuted lookups, read the resident key length and its end bytes, and destroy the collection. Maps also allocate and read a separate two-word value per key. The input and query buffers are prepared before timing. Short ASCII route IDs are 7–10 bytes long. Long IDs add a shared 17-byte path. Modes 0 and 2 are all hits. Modes 1 and 3 replace every fourth query with an absent key of the same length.

Both Vive arms run the same lifecycle. The borrowing arm passes an interior byte view, while the copying arm builds and frees a temporary `PackedBytes` for each lookup. The allocator checks that the copying arm performs exactly `n` additional allocations. Rust uses `HashMap<Box<[u8]>, _>` and `HashSet<Box<[u8]>>` with slice queries. C++ uses `unordered_map` and `unordered_set` with transparent span queries. Both controls use the same structural hash as Vive, with the hash stream checked independently for boundary lengths, route keys and three full-hash collisions.

From `core/`, choose an available physical core for the 24 balanced four-arm blocks. Each timed sample includes four complete lifecycles.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/packed-lookup/measure.py \
  --out /tmp/vive-packed-lookup --source-revision "$(git rev-parse HEAD)" --cpu 30
```

[Recorded timing and allocation results](RESULTS.md)
