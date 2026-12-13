# Collection methods

Use the [Rust 1.88 method table](rust-collections-1.88.tsv) to find the Vive procedures for a Rust collection method. Look up `rust_type` and `rust_method` together. Read `scope` for differences in inputs, ownership and failure behavior before translating the call. For the current library, start with the [collection guides](../README.md) and [coverage by family](../COVERAGE.md).

## Read a row against its source

For heap length and capacity in the current SDK, use `heap_len(&heap)?`
and `heap_capacity(&heap)?`. The dated table keeps its original names.

For `HashMap::get_disjoint_mut`, the row names two Vive operations. `map_get_disjoint_mut` opens a batch of edits. `map_disjoint_close` returns the edited map. The `vive_definitions` line numbers refer to the commit in that row’s `vive_source` column. From the repository root with the cited commit available, print both declarations.

```sh
git show 8648cf8d159f10c70ad1821a7e3661d5c4a35149:core/std/owned_hash_map.vive | sed -n '959p;1008p'
```

Suppose the map holds `2 → A` and `5 → B`. Opening a batch for `[5, 9, 2, 9]` yields a ticket holding the map and four value slots in query order, `[B, vacant, A, vacant]`. Both misses for `9` are valid. Asking for `[5, 5]` would try to transfer `B` twice, so the call refuses and returns the original map. Allocation refusal also returns the original map.

Swap the two values and close with `[A, vacant, B, vacant]` to recover `2 → B` and `5 → A`. Closing with a value at a previously vacant position returns the ticket and slots for correction. The caller can use the map again after a successful close. This transfer and return of ownership accounts for the **limited** classification. The [example client](../../bench/hash-disjoint/receiver.vive) exercises swaps and retries. See the [current implementation](../owned_map_core.vive) and [recorded comparison](../../bench/hash-disjoint/README.md).

## Interpret the counts

The table covers 134 stable inherent methods on five collections. Each row links its Rust declaration. The Vive definitions span several revisions, so the counts summarize the inspected APIs. The linked studies give the workload, compiler and results for each measured operation.

| Rust collection | Direct | Limited | Composable | Missing | Unsafe Rust only | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| LinkedList | 11 | 7 | 0 | 0 | 0 | 18 |
| BinaryHeap | 14 | 9 | 0 | 0 | 0 | 23 |
| BTreeMap | 7 | 22 | 1 | 0 | 0 | 30 |
| HashMap | 10 | 21 | 1 | 0 | 1 | 33 |
| HashSet | 9 | 21 | 0 | 0 | 0 | 30 |
| Total | 51 | 80 | 2 | 0 | 1 | 134 |

- **Direct** means a checked Vive procedure exposes the behavior.
- **Limited** means the key types, result, lifetime, allocation or error behavior differ. Read the row’s `scope` for the specific difference.
- **Composable** means the client combines public operations. Both rows are map insertions that return a displaced value.
- **Missing** counts methods without a corresponding checked operation in the inspected source.
- **Unsafe Rust only** records Rust’s `get_disjoint_unchecked_mut`, whose caller must guarantee distinct keys.

Separate inventories cover [Vec](../../bench/vector-truncate/results/rust-vec-1.88.tsv), [VecDeque](../../bench/deque-transfer/results/rust-vecdeque-1.88.tsv), [BTreeSet](../../bench/btree-order/results/rust-btreeset-1.88.tsv), [generic slices](SLICE.md) and [text](TEXT.md). Trait methods, unstable allocator methods and iterator adapters fall outside the five-collection count.

## Choose an operation by what the caller needs back

### Insert a key and keep the old value

`map_insert_if_absent` keeps the resident pair when the key already exists. To replace its value and recover the previous one, use `map_entry`. An occupied entry gives the caller the old value and a ticket. Pass the ticket and new value to `map_close`. For a vacant entry, pass the ticket and value to `map_vacant_insert`. For a set, `set_replace` returns the displaced resident on a hit and the candidate on a growth refusal. [Entry guide](../owned-collections.md) · [Map source](../owned_map_core.vive) · [Set source](../owned_hash_set.vive)

### Visit, edit or remove residents

- **Ordered maps** yield separate key and value references that borrow the map and survive disposal of the iterator and its clones. Opening a range or cloning a cursor can refuse allocation for the path through a nonempty tree. [Ordered iteration](../../bench/btree-iteration/README.md)
- **Mutable hash-map iteration** lends the stored key on request. The caller can edit or replace the value and must return it before advancing or recovering the map. For several simultaneous edits, use the batch above. [Mutable map visits](../../bench/map-mut/README.md)
- **Hash-set filtering** lends each key in its original slot. Keep it, take it or close early to recover the set. Set algebra takes both inputs for the duration of the scan and returns both on close. [Filtering](../../bench/hash-filter/README.md) · [Set algebra](../../bench/set-algebra/README.md)
- **Heap traversal** exposes an indexed shared slice in heap order. A retain cursor lends each resident and can transfer a rejected value before restoring heap order. [Heap implementation](../binary_heap.vive) · [Predicate retention](../../bench/heap-retain/README.md)

### Reuse storage after removing entries

| Collection | Clear, drain and capacity |
| --- | --- |
| Linked list | Check emptiness through a shared reference. Clear disposes of elements from front to back and retains both arenas for subsequent pushes. Appending two nonempty lists moves the shorter sequence and can refuse growth. [Source](../linked_list.vive) · [Clear and refill example](../../bench/linked-list/clear.vive) · [Ownership checks](../../bench/linked-list/README.md) |
| Heap | Read capacity through a shared reference. Both reserve operations return the original heap on refusal. Clear retains storage, and a double-ended drain transfers elements and returns an empty heap with its storage on close. Shrinking preserves priority and backing order without another comparison. [Storage](../../bench/heap-storage/README.md) · [Drain](../../bench/heap-drain/README.md) · [Shrink](../../bench/sequence-shrink/README.md) |
| Hash map and set | Read emptiness and capacity through a shared reference. Clear disposes of residents and retains backing allocations. Set clear also resets the directory, insertion position and free list. A drain transfers residents and returns the table on close. Values with outstanding resource obligations need explicit settlement. The eight reserve and shrink rows are limited because of their failure behavior. [Storage](../../bench/hash-storage/README.md) · [Drain](../../bench/hash-drain/README.md) · [Resize](../../bench/hash-resize/README.md) |

### Supply a hash procedure

A zero-capacity map or set allocates buckets on reservation or insertion. A collection with a custom policy owns its builder and lends it through `hasher`. Its checked hash procedure receives the builder and a borrowed key in one call. Rust’s `BuildHasher` creates a hasher for each key. If a positive-capacity constructor refuses allocation, the caller recovers the original builder. [Policy source](../hash_policy.vive) · [Choosing a hash procedure](../owned-collections.md) · [Constructor and lookup checks](../../bench/hash-bound/README.md)
