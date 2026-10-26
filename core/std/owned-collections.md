# Deques, maps and sets of owned values

Import a collection relative to your source file. Its representation is private, and its operations are ordinary generic Vive procedures:

| Library | Public operations | Ownership on success |
| --- | --- | --- |
| [Deque<T>](owned_deque.vive) | `deque_init`, `deque_push_front/back`, `deque_pop_front/back`, `deque_len`, `deque_open/close`, `deque_drop` | Push moves the item in; pop moves the resident item out. Indexed open/close permits reading or editing a resident item. |
| [HashMap<K,V>](owned_hash_map.vive) | `map_init`, `map_put`, `map_insert`, `map_contains`, `map_open/close`, `map_take_entry`, `map_remove`, `map_len`, `map_drop` | Put replaces the value of an equal key and keeps the original key. Insert keeps the original pair on a duplicate, drops the incoming pair, and returns an inserted flag. |
| [HashSet<K>](owned_hash_set.vive) | `set_init`, `set_insert`, `set_contains`, `set_take`, `set_erase`, `set_len`, `set_drop` | Duplicate insert drops the incoming key and returns zero. Take returns the original stored key; erase drops it. |

Failed allocation during insertion leaves both the collection and the incoming values with the caller. A membership query, successful or not, keeps its query key. On a hit, `map_take_entry` returns the original stored key **and** its value; `map_remove` drops the stored key and transfers the value. A miss leaves the outputs vacant. Dropping a collection drops everything still in it. The [example](../examples/owned-collections.vive) passes a record containing an owned payload through a deque and a map:

```sh
lake exe vive run examples/owned-collections.vive
# {"status":"ok","result":42}
```

**Reading a move-only element.** On a hit, `map_open map query ticket value` returns the actual resident value. The private ticket owns the map, the original stored key, its hash and the index of the temporarily vacant bucket. The checker rejects another use of the map until `map_close ticket value map` puts the value back in that bucket. Close neither hashes the key nor allocates. `deque_open` uses a logical index and has the same ownership rule. On a miss the collection stays live. Dropping a ticket instead destroys the remaining collection and, for a map, the stored key; the caller still owns the extracted item and must move it or drop it.

**Keys.** A procedure that hashes or compares its type parameter declares it as `K:key`. Words compare by their unsigned value, owned word arrays by their length and contents, and records by their fields in declaration order. Equal records with independent allocations therefore work as lookup keys. Full-hash collisions are resolved by comparing contents. Keys may be nested records of key types; buffers, indexed storage, and records containing them are not key types. Values have no key bound. The deterministic hash is intended for trusted inputs; this release provides neither keyed hashing for hostile input nor user-defined equality.

**Implementation and cost.** A deque is a power-of-two ring; access at either end and by index is O(1), and push is amortized O(1). Map keeps its buckets in one allocation. Each occupied bucket holds the cached full hash, key and value together. It probes linearly, grows before crossing 75% occupancy, and closes holes after deletion by shifting resident entries backward. Growth allocates the new table before moving any entries; a refusal leaves the original table intact. Lookup, insert and removal take expected O(1) probes given well-distributed hashes, with O(n) worst case. Hashing or comparing a key also costs the time needed to read its contents. Set uses the map with an empty mapped record, so it needs no separate value allocation.

These algorithms live in the three imported files. The compiler supplies generic records, private representations, and `slots<T>`: indexed storage in which each slot is independently vacant or owns one element. `slots.move` checks the source and destination before changing either, even when transferring within one allocation. `owner.from dst a b` creates an owned array directly from word values; failed allocation leaves `dst` vacant. An explicit `fault` is distinct from an ordinary refusal: checked execution destroys the live owners in every active frame and stops. The reference CLI reports the fault location; the scalar native export returns false without writing its output.

The [Lean storage model](../Vive/OwnedSlots.lean) proves ownership conservation for sparse storage, moves and disposal. It does not establish refinement of the checker, native emitter, or the full ring and hash algorithms. The [conformance suite](../bench/owned-collections/check.py) exercises those paths through the public compiler, including unequal keys with identical full hashes, growth refusal, entry access and destruction. [Native C++ and Rust measurements](../bench/owned-collections/README.md) include full record lifetimes.
