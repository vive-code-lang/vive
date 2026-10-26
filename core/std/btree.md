# Ordered maps and sets

Import `btree.vive` for `BTreeMap<K,V>` and `btree_set.vive` for `BTreeSet<K>`. Search uses structural order on `K:key`. A key can be a word, an owner ordered by its words, or a record whose fields support ordering. The payload has no comparison bound.

| Map operation | Result |
| --- | --- |
| `btree_init`, `btree_len` | Construct a map with an entry reservation, or read its size. An unsuccessful initialization produces no map. |
| `btree_try_insert` | Move a new key and value into the map. On a duplicate or allocation refusal, the caller retains the map and both incoming objects. The existing binding survives. |
| `btree_contains`, `btree_get_word` | Read membership or a word-valued binding. The caller keeps the search key on either exit. |
| `btree_take`, `btree_pop_first`, `btree_pop_last` | Transfer the resident `KeyValue<K,V>` matching the query, the least key, or the greatest key. Failure returns the map. |
| `btree_drop`, `btree_release_empty` | Drop a map of disposable contents, or release the now-empty storage after draining values that require explicit settlement. |

The set wraps the same tree. Its operations are `btree_set_init`, `btree_set_len`, `btree_set_try_insert`, `btree_set_contains`, `btree_set_take`, `btree_set_pop_first`, `btree_set_pop_last` and `btree_set_drop`. Taking or popping transfers the original key. A set cursor opens at an end with `btree_set_cursor`, or at a bound with `btree_set_cursor_bound`. A nonzero reverse flag traverses toward smaller keys. Read the original key from the visit through its read-only `entry.key` projection, then close the visit to advance. `btree_set_cursor_close` returns the set.

## Ordered cursors

`btree_cursor_start` positions a cursor at the least key. `btree_cursor_seek` finds the least key greater than or equal to the query, or strictly greater when its exclusive flag is set. `btree_cursor_last` starts at the greatest key. `btree_cursor_seek_back` starts at the greatest key below or equal to its bound, or strictly below when exclusive. Each call fixes the direction of subsequent visits. Success transfers the map into the cursor. A bound beyond the available keys in the traversal direction produces an empty cursor. If the path allocation fails, the caller keeps the map.

`btree_cursor_next` moves out a resident value together with a visit that holds the map, position and original key. The client can compare the key with a query using `btree_visit_cmp`, or read a word key with `btree_visit_key_word`. A client that needs the original generic key can borrow its visit with `ref.local view visit` and project `ref.field resident view key`. Nested record fields and owner spans can then be read in place. Drop all these loans before closing the visit. To update the binding, return a value of the same type through `btree_visit_close`. This recovers the cursor and preserves key order. `btree_cursor_close` returns the map at any cursor position, including after exhaustion. An unsuccessful `next` retains the cursor. The checked programs exercise early close and both kinds of seek. [Cursor example](../bench/ordered/traversal.vive)

## Storage and costs

Each node holds up to nine entry indices and ten child indices. A non-root node holds at least four entries. Insertion splits a full node before descending. Removal borrows from a sibling or merges children before descent, then contracts an empty root. All leaves have the same depth. Keys and payloads occupy typed slots. Balancing moves indices, and arena growth can relocate the backing allocation while preserving the elements. Separate free lists recycle removed nodes and vacant entry slots.

A search or an edit visits O(log n) nodes. Growing the arenas takes O(n) for that insertion, with geometric growth across a sequence of insertions. Scanning k consecutive entries after seeking in either direction takes O(log n + k) node work and O(log n) scratch words. Structural key comparisons additionally depend on the size of the compared keys.

Core checks moves, loans, both procedure exits and disposal obligations. The algorithm tests inspect node occupancy, subtree bounds, leaf depths, arena reuse, original owner identity and release order. The Lean growth theorems concern the indexed storage operations. The tree balancing algorithms and the generated native code have behavioral tests. [Ordered collection tests](../bench/ordered/README.md)
