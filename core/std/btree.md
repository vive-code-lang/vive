# Ordered maps and sets

A full read iterator owns a `BTreeRange` and its remaining element count. Forward and reverse steps edit the stored range directly. Cloning duplicates the range and copies the remaining count. Both iterators borrow the same tree. [Iterator implementation](btree.vive)

Use the ordered collections when keys need comparison-based lookup or traversal in key order. Import `btree.vive` for `BTreeMap<K,V>` and `btree_set.vive` for `BTreeSet<K>`. Search requires `K:ord`. A word, a word owner, or a structurally ordered record can serve as a key. A record or resource can also mark just its priority fields with `order`. Equal priorities identify the same entry even when the keys own different payloads. On a duplicate, `btree_try_insert` and `btree_set_try_insert` preserve the resident and return the incoming key. An occupied `btree_entry` disposes of the incoming candidate, so that operation also requires a key with an implicit disposer. Map values have no comparison bound. [Projected keys and custody checks](../bench/btree-order/README.md)

| Map operation | Result |
| --- | --- |
| `btree_init`, `btree_len` | Construct a map with an entry reservation, or read its size. An unsuccessful initialization produces no map. |
| `btree_try_insert` | Move a new key and value into the map. On a duplicate or allocation refusal, the caller retains the map and both incoming objects. The existing binding survives. |
| `btree_entry` | Consume a candidate key and open an occupied or vacant entry without allocating. |
| `btree_get_key_value`, `btree_get` | Borrow the resident key/value pair or its value from a shared map. A miss leaves the output vacant. |
| `btree_contains`, `btree_get_word` | Read membership or a word-valued binding. The caller keeps the search key on either exit. |
| `btree_remove_entry`, `btree_remove` | Borrow a query of the key type. The first returns the original resident pair. The second returns the value and disposes of the resident key, which requires an implicit disposer. Both preserve the query and leave the output vacant on a miss. |
| `btree_take`, `btree_pop_first`, `btree_pop_last` | Transfer the resident `KeyValue<K,V>` matching the query, the least key, or the greatest key. Failure returns the map. |
| `btree_clear`, `btree_clear_reuse` | Remove all entries in ascending key order. `clear` releases the backing storage. `clear_reuse` retains it for a subsequent fill. |
| `btree_drop`, `btree_release_empty` | Drop a map of disposable contents, or release the now-empty storage after draining values that require explicit settlement. |

The set wraps the same tree. Its operations are `btree_set_init`, `btree_set_len`, `btree_set_try_insert`, `btree_set_contains`, `btree_set_take`, `btree_set_pop_first`, `btree_set_pop_last` and `btree_set_drop`. Taking or popping transfers the original key. A set cursor opens at an end with `btree_set_cursor`, or at a bound with `btree_set_cursor_bound`. A nonzero reverse flag traverses toward smaller keys. Read the original key from the visit through its read-only `entry.key` projection, then close the visit to advance. `btree_set_cursor_close` returns the set.

## Borrowed lookups

`btree_get_key_value` returns a reference to the resident pair and `btree_get` returns a reference to its value. Both take a shared map view and a separate shared query. The returned reference is tied to the map, so a caller can release the query immediately, read the original binding or use its key for another lookup. The same rule lets `btree_set_get` return the resident key from a shared set. Close the returned reference and the collection view before mutating the collection. None of these lookups allocate or take a binding out of its slot. [Owned query and resource examples](../bench/ordered/custody.vive)

A visit lends its resident key with `btree_visit_key`. Occupied and vacant entries lend their respective keys with `btree_occupied_key` and `btree_vacant_key`. Each result keeps its ticket view alive until the loan is released.

## Shared iteration

`btree_iter` and `btree_set_iter` open at both ends. `*_iter_next` and `*_iter_next_back` consume from the same remaining interval. `*_iter_len` reads its exact size. A map yields references to its resident pairs and a set yields references to its resident keys. These references stay usable after the iterator closes while the original tree view remains live.

`*_iter_try_clone` copies both traversal paths and the remaining length. Either iterator can then advance without moving the other. Bounded ranges also support `*_range_try_clone`. A copy of a nonempty position can refuse allocation. Its source remains usable on either exit. Empty positions need no path allocation. [Bounded set example](../spec/examples/ordered-iterator-clone.vive) · [Rust comparison](../bench/btree-iteration/README.md)

## Shared set ranges

Open a shared set range with `btree_set_range_all`, `btree_set_range_from`, `btree_set_range_to`, or `btree_set_range`. Each bounded endpoint accepts a strictness flag. A zero flag includes the endpoint. Alternate `btree_set_range_next` and `btree_set_range_next_back` to borrow keys in either order. The two ends share one unvisited interval and stay empty after meeting. A retained key remains valid after closing the range while the same shared set view is live.

The wrapper holds the map's two traversal stacks. Its private declaration fixes which field of the set each stack belongs to. Opening a range can refuse allocation, and the caller keeps the set on either exit. Advancing an open range reuses the stacks. [Checked set range](btree_set.vive) · [Mixed traversal and allocation failures](../bench/btree-bounds/range_check.py)

## Shared extrema and set relations

`btree_first_key_value` and `btree_last_key_value` return a shared reference to the resident map entry. `btree_set_first` and `btree_set_last` return a shared reference to the resident set key. Each follows one tree spine without allocating and takes the refusal exit on an empty tree. `btree_read_len` and `btree_set_read_len` read the size through a shared view. `btree_is_empty` and `btree_set_is_empty` read emptiness through the same view.

`btree_set_is_subset`, `btree_set_is_superset`, and `btree_set_is_disjoint` return a word boolean on success. The smallest and largest keys can settle the comparison before either reader opens, including when disjoint ranges meet at an equal key. For comparable sizes that still need a scan, two ordered readers merge the streams in linear time. When the smaller input is at most one sixteenth the size of the larger one, one reader visits the smaller input and probes the other tree. Allocation refusal returns both views intact so the caller can retry. [Rust comparison, refusals and timings](../bench/btree-relations/README.md)

## Lazy set algebra

Open `btree_set_union`, `btree_set_intersection`, `btree_set_difference` or `btree_set_symmetric_difference` with two shared views. Advance the returned position with `btree_set_algebra_next` and the same two views in the same order. Each successful step lends one resident key in ascending order. Closing the position releases its paths. A retained key still borrows the two original views, and exhaustion stays fused.

Union selects the left resident on equal keys. Intersection selects the left resident when merging, the smaller set's resident when searching a much larger set, and the left endpoint when the ranges only touch. Difference returns only left residents. Opening may refuse allocation, with both owners and their contents preserved. Subsequent steps allocate no storage. [Tagged residents and allocation checks](../bench/btree-set-algebra/README.md)

`btree_set_algebra_size_hint` reads finite lower and upper bounds on the number of keys still to be yielded. It takes the same two views and position as `btree_set_algebra_next` and leaves the position in place. A fork starts with the same bounds and then tracks its own advances. When the position is exhausted, both bounds are zero. [Rust comparison and suffix checks](../bench/btree-set-algebra/check_hints.py)

## Consuming iteration

`btree_into_keys` and `btree_into_values` consume the map. Use `btree_into_keys_next` or `btree_into_values_next` to take the front, or their `_back` variants to take the back. Each step transfers the selected resident and disposes of its partner. Both ends draw from the same iterator. To settle unread pairs yourself, recover it with `btree_into_projection_pairs`.

`btree_into_iter` and `btree_set_into_iter` consume their tree and reuse its backing storage. The first step from each end descends a spine. Further steps advance through the same topology. Conversion, advancement, and disposal allocate nothing. `*_into_len` reads the exact number of unvisited entries. `*_into_next` and `*_into_next_back` transfer each original map entry or set key once, in ascending or descending order. The two ends can alternate. Both stay empty after meeting.

The iterators are opaque resources. Use `*_into_drop` to dispose of the remainder in ascending order. If the keys or values require explicit settlement, transfer them all and call `*_into_release_empty`. A premature empty-only release returns the same iterator for retry. The checker rejects silently abandoning the iterator. [Ownership and Rust comparison](../bench/btree-into/README.md)

## Clearing a tree

`btree_clear` and `btree_set_clear` dispose of the entries in ascending order. For a map, the key is disposed of before its value. The empty tree holds no backing allocation. If its first insertion is refused, the caller still owns the empty tree and the incoming key and value. An empty tree supports the same lookups, cursors and ranges as one initialized with a reservation.

Use `btree_clear_reuse` or `btree_set_clear_reuse` when the tree will be refilled and its existing storage should be kept. Both clear policies require keys and values that can be disposed of implicitly. For entries that require explicit settlement, drain an owning iterator and settle or transfer each yielded entry. `btree_into_reuse_empty` or `btree_set_into_reuse_empty` returns the empty collection with its original backing storage. A premature request returns the same iterator at the same position. [Clear and refill checks](../bench/btree-into/README.md#clearing-and-refilling)

## Occupied and vacant entries

`btree_entry` moves the map into a ticket. On a hit, the caller receives a `BTreeOccupied<K,V>` and the resident value. The ticket keeps the original resident key and the equal incoming key is dropped. Return the edited or replacement value through `btree_occupied_close` to recover the map. A value that requires explicit settlement can leave the map this way.

`btree_entry_recover_key` performs the same lookup but returns the incoming key on a hit. The occupied ticket keeps the original resident key, even if both keys compare equal by priority. This lets a caller settle or reuse a distinct incoming resource with no implicit disposer. On a miss the vacant ticket owns the incoming key as usual. [Resource-key entry checks](../bench/btree-order/README.md)

On a miss, the caller receives a `BTreeVacant<K,V>` containing the incoming key. `btree_vacant_close` returns the map and that key. `btree_vacant_insert` accepts a value and returns the map on success. If allocation is refused, the caller recovers the ticket and the value and may retry or cancel. Both ticket types expose the key through a read-only `key` field. Its borrow must end before closing the ticket or inserting.

A vacant ticket saves the leaf and insertion position. When there is room in that leaf and an entry slot is available, insertion uses the saved position directly. A full leaf or full backing allocation takes the normal splitting and growth path. After a refused insertion, retry searches again because a backing arena may have grown. [Entry custody examples](../bench/ordered/custody.vive)

## Replacing an equal key

`btree_set_replace` returns a `BTreeSetReplace<K>`. Match `Inserted`, `Displaced old`, or `Refused candidate` directly, or keep the result while editing the set. A displaced key is the previous resident. An insertion refusal returns the original candidate. Both transfer their full settlement duty. [Resource-key example](../bench/btree-order/keys.vive)

For maps, `btree_replace_or_vacant` replaces an equal key in its existing entry slot, preserves its value and returns the former key. This path needs no allocation. On a miss, the caller receives a vacant ticket holding the map and the incoming key, and can insert a value or recover both through `btree_vacant_close`. [Replacement checks and timings](../bench/btree-order/README.md#replacing-a-resident-set-key)

## Ordered cursors

`btree_cursor_start` positions a cursor at the least key. `btree_cursor_seek` finds the least key greater than or equal to the query, or strictly greater when its exclusive flag is set. `btree_cursor_last` starts at the greatest key. `btree_cursor_seek_back` starts at the greatest key below or equal to its bound, or strictly below when exclusive. Each call fixes the direction of subsequent visits. Success transfers the map into the cursor. A bound beyond the available keys in the traversal direction produces an empty cursor. If the path allocation fails, the caller keeps the map.

`btree_cursor_next` moves out a resident value together with a visit that holds the map, position and original key. The client can compare the key with a query using `btree_visit_cmp`, or read a word key with `btree_visit_key_word`. A client that needs the original generic key can borrow its visit with `ref.local view visit` and project `ref.field resident view key`. Nested record fields and owner spans can then be read in place. Drop all these loans before closing the visit. To update the binding, return a value of the same type through `btree_visit_close`. This recovers the cursor and preserves key order. `btree_cursor_close` returns the map at any cursor position, including after exhaustion. An unsuccessful `next` retains the cursor. The checked programs exercise early close and both kinds of seek. [Cursor example](../bench/ordered/traversal.vive)

`btree_read_try_clone` forks a directional shared cursor at its exact position. The copy borrows the same map view. An active copy keeps its traversal direction, including after a bounded seek. It allocates one O(height) traversal stack for a nonempty remainder and leaves the original usable on refusal. Exhaustion needs no new allocation. [Forward, reverse and bounded clone checks](../bench/btree-bounds/clone_check.py)

## Mutable iteration

`btree_iter_mut` and `btree_values_mut` take the map and return an exact-size iterator. For a bounded scan, use `btree_range_mut`, `btree_range_mut_from` or `btree_range_mut_to`. A zero strictness flag includes its endpoint. Bounds borrow the same key type as the map. Opening reserves two traversal stacks and returns the original map on refusal.

Advance with `btree_iter_mut_next` or `btree_iter_mut_next_back`. Both ends consume one shared interval. A visit yields the original value and a ticket that owns its key and the iterator. An entry visit lends its key through `btree_iter_mut_key`. A value-only ticket keeps the key private. Return the original or a replacement value with `btree_iter_mut_put` before the next visit. `btree_iter_mut_close` recovers the map at any position. Advancing, putting and closing an open iterator allocate no storage.

Rust permits several disjoint mutable value references to remain live across later visits. Vive's checked iterator permits one outstanding value. [Mixed-end traversal, early close and allocation refusal](../bench/btree-mut/README.md)

## Storage and costs

Each node holds up to nine entry indices and ten child indices. A non-root node holds at least four entries. Insertion splits a full node before descending. Removal borrows from a sibling or merges children before descent, then contracts an empty root. All leaves have the same depth. Keys and payloads occupy typed slots. Balancing moves indices, and arena growth can relocate the backing allocation while preserving the elements. Separate free lists recycle removed nodes and vacant entry slots.

A search or an edit visits O(log n) nodes. Growing the arenas takes O(n) for that insertion, with geometric growth across a sequence of insertions. Scanning k consecutive entries after seeking in either direction takes O(log n + k) node work and O(log n) scratch words. Structural key comparisons additionally depend on the size of the compared keys.

Core checks moves, loans, both procedure exits and disposal obligations. The algorithm tests inspect node occupancy, subtree bounds, leaf depths, arena reuse, original owner identity and release order. The Lean growth theorems concern the indexed storage operations. The tree balancing algorithms and the generated native code have behavioral tests. [Ordered collection tests](../bench/ordered/README.md)
