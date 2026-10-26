# Borrowed byte keys

An owned `PackedBytes` key can be looked up with a byte view. The caller can pass a window of a larger input, including an empty window at its end. The map returns either both the original resident key and value or just the value. The set returns its resident key. All returned references borrow the collection.

The borrowed hash folds the owner’s word count, the big-endian words with a zero-padded tail, and the exact byte count, then applies the structural hash finalizer once. Equality checks byte length and every packed word. Distinct keys that share a bucket or a full hash are compared by contents.

The native suite checks valid and invalid windows, empty keys, prefixes differing only in trailing zeros, lengths across aligned and unaligned word boundaries, duplicates, growth, misses and three distinct keys with the same complete hash. Hits overwrite the mutable input before reading either resident reference. The independent allocator model counts every allocation made while building the collection. Lookup succeeds when the allocator would deny its next request, and the caller cannot drop a map while a result reference is live.

From `core/`, run the independent Python oracle, native allocator and Lean interpreter.

```sh
CC=gcc python3 bench/packed-lookup/check.py --sanitize
```
