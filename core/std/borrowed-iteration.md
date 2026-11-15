# Borrowed collection iteration

A borrowed iterator is tied to the exact view used to construct it. Call the constructor with a shared view and keep that view until you drop the iterator and its returned items. A scoped record such as `VectorIter<T>@vec` belongs to that exact `vec`, including on an error return. Another view with the same type cannot advance it. The iterator carries its position and the generated code takes the view as an argument. There is no stored runtime anchor pointer. [Checker](../Vive/Core/Check.lean) · [Scope regression cases](../bench/scoped-records/check.py)

| Collection | Constructors | Traversal |
| --- | --- | --- |
| `Vector<T>` | `vector_iter` | `next` and `next_back` share a half-open interval and `len` reports the remainder. [Source](vector_iter.vive) |
| `Deque<T>` | `deque_iter` | Both ends follow logical order across a wrapped ring. `len` tracks the unvisited interval. [Source](owned_deque.vive) |
| `LinkedList<T>` | `list_iter` | Both ends follow private node links. `len` counts unvisited nodes after mixed traversal. [Source](linked_list.vive) |
| `HashMap<K,V>` | `map_iter`, `map_keys`, `map_values` | Pair, key and value iterators share one bucket scan. A projection can be cloned at its current position. Its length counts unvisited residents, and yielded references remain anchored to the map after the iterator closes. Physical order depends on the table. [Source](owned_hash_map.vive) |
| `HashSet<K>` | `set_iter` | `next` returns a borrowed key and skips vacant cells. `len` counts remaining keys. [Source](owned_hash_set.vive) |
| `BTreeMap<K,V>` | `btree_range_all`, `btree_range_from`, `btree_range_to`, `btree_range` | `btree_range_next` and `btree_range_next_back` meet once and remain exhausted. Each endpoint selects inclusive or exclusive bounds. [Source](btree.vive) |
| `BTreeSet<K>` | `btree_set_range_all`, `btree_set_range_from`, `btree_set_range_to`, `btree_set_range` | `btree_set_range_next` and `btree_set_range_next_back` borrow resident keys from the same shared set and stay empty after meeting. [Source](btree_set.vive) |
| `BTreeMap<K,V>` | `btree_read_start`, `btree_read_from` | A forward or reverse walk holds one search path. `btree_read_next` returns the resident binding. `btree_bound` and `btree_set_bound` also return a single borrowed result. [Map](btree.vive) · [Set](btree_set.vive) |

The declaration query reports both the nominal anchor type and the formal's `loanFrom` view. A scoped record requires a live Vive view, so the owning host exporter rejects a freestanding handle to it. The small host fixture exercises a word-only position. Removing the anchor and its view association gives an ordinary control that the exporter accepts. [Declaration query](../design/checked-declarations.md) · [Owning export test](../bench/scoped-records/check_host.py)

## Checking the implementations

From `core`, build the default targets and `nativeOwn`. The following drivers cover exact iterator length, alternating ends, early termination, allocation refusal, resource disposal, invalid root substitution and outstanding item loans. The map/set controls compare returned rows with Rust independently of hash table order. The B-tree suite compares actual ordered histories with `std::collections::BTreeMap`.

```sh
lake build
lake build nativeOwn
python3 bench/scoped-records/check.py --sanitize
python3 bench/scoped-records/check_host.py
python3 bench/shared-iteration/check.py --sanitize
python3 bench/btree-bounds/check.py --sanitize
python3 bench/btree-bounds/range_check.py --sanitize
python3 bench/btree-bounds/range_check.py --set --sanitize
python3 bench/btree-bounds/range_check.py --sanitize --directional
```

The auxiliary store driver also compares every callback key and payload, destination bytes on short writes, and the result of callback cancellation. Its control links the release `MemoryNodeStore` from DefraDB Rust revision `76e33a06`. Build that control with the release artifacts and pass it to `aux_full_check.py` through `--oracle`. `--entry aux_scan_range` selects the double-ended implementation. The default entry uses the one-path reader. [Link the release oracle](../bench/btree-bounds/build_oracle.py) · [Callback comparison](../bench/btree-bounds/aux_full_check.py) · [Matched prefix benchmark](../bench/btree-bounds/aux_study.py)

The shared-iteration benchmark times construction, optional deletion or rotation, a chosen number of complete passes, and disposal. It links Vive and Rust in one executable, verifies each result independently and keeps setup-only controls. [Benchmark driver](../bench/shared-iteration/perf/measure.py)
