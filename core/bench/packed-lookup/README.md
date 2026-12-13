# Borrowed byte keys

Search a collection of owned `PackedBytes` keys directly with `query[offset,count]`. The window may span part of a larger input or consist of zero bytes at its end. The lookup hashes the window and compares it to resident keys without allocating a temporary key. Use the [packed-key construction fixture](../packed-bytes/README.md) when you need to keep your own copy.

| Operation | Result on a hit |
| --- | --- |
| `map_get_key_value_bytes` | References to the key and value stored together in the map. |
| `map_get_bytes` | A reference to the resident value. |
| `set_get_bytes` | A reference to the resident key. |
| `map_remove_entry_bytes` or `set_take_bytes` | Ownership of the removed entry or key. |

A reference returned by a lookup borrows the collection. In the [client](probe.vive), a successful map lookup is followed by a write to the query window, then a read of the original key and value through those references. The caller must keep the map alive through the final read. The removal fixtures exercise the transfer of ownership by reinserting the returned key.

The borrowed hash folds the packed word count, big-endian words with zero padding at the tail, and exact byte count. It applies the structural hash finalizer once. Equality compares the lengths and contents, distinguishing a trailing zero from padding and different keys with the same full hash. [Map implementation](../../std/owned_hash_map.vive) · [Set implementation](../../std/owned_hash_set.vive)

## Check a window lookup

From `core/` with the [pinned toolchain](../../lean-toolchain), Python 3 and GCC with sanitizer support, run the [lookup driver](check.py).

```sh
lake build vive nativeC
CC=gcc python3 bench/packed-lookup/check.py --sanitize
```

The driver prints a native summary for each operation followed by the reference summary. It checks full-hash collisions, unaligned and invalid windows, duplicates, growth and misses against an independent model. The allocator can refuse the next request after construction. A successful lookup under that condition exercises the allocation-free path.

## Native lifecycles

The [measurement driver](measure.py) runs two Vive arms, Rust and C++. Each arm reserves a table, builds it with `n` owned keys, makes `n` permuted queries, reads the resident key length and end bytes, and destroys the collection. The map also allocates and reads a separate two-word value per key. Input and query buffers are ready before timing. Short IDs contain 7–10 bytes, long IDs add a shared 17-byte path, and the mixed cases miss on every fourth query.

The [fixture](fixture.vive) defines `LookupMap` and `LookupSet` for both the
[borrowing](borrowed.vive) and [copying](copying.vive) clients. The copying
client lends a fresh `packed_from(...)?` query to each lookup. The caller
frees the copy on either outcome. A hit still borrows the collection.
The fixture’s `next_key` lends one length-prefixed payload and advances
the cursor. A truncated input key refuses construction. A truncated final
query counts as a miss in the [lookup loop](lifecycle.vive).

The copying Vive arm constructs and frees one temporary key per lookup. The allocation audit checks for exactly `n` extra allocations compared with borrowing. Rust queries boxed byte slices by slice, and C++ uses transparent span queries. All arms use the same structural hash.

From `core/`, run the following on Linux with Clang, clang++ and Rust for digests, allocator counts and hash-stream checks. To include timing, append `--cpu "$CPU"` with the logical CPU assigned to the run. Each timed sample covers four complete lifecycles, with 24 balanced four-arm blocks. [Recorded timing and allocation results](RESULTS.md)

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/packed-lookup/measure.py \
  --out /tmp/vive-packed-lookup --source-revision "$(git rev-parse HEAD)"
```
