# Collection methods

The table maps 134 stable inherent methods in Rust 1.88 to the Vive library. The opt-in builder constructors and anchored builder accessors cite the policy implementation at `c7f1c96e`. Mutable ordered-map iteration cites `42ed841f`, disjoint hash-map lookup cites `8648cf8d`, mutable linked-list iteration cites `19c0c5c6`, mutable hash-map iteration cites `0499782b`, hash drains cite `6c3e19c1`, map filtering cites `a7875a9c`, hash-set filtering cites `8db2f8b1`, other hash methods cite `9aa25596`, ordered map retain cites `20d3d2da`, heap retain cites `bb221c1f`, the two heap shrink entries cite `d87d4b9a`, hash removal and projected iterators cite their implementation revisions below, borrowed ordered removal cites `4e1275bc3`, and the remaining entries cite `a9944a03`. Each row links the exact Rust declaration and gives the file and line of every named Vive operation. This inventory covers the five families below. Vec, VecDeque and BTreeSet have separate inventories. Trait methods, allocator-specific unstable methods, iterator-adapter methods and primitive-slice algorithms are outside this count. [Method table](rust-collections-1.88.tsv) · [Vec methods](../../bench/vector-truncate/results/rust-vec-1.88.tsv) · [VecDeque methods](../../bench/deque-transfer/results/rust-vecdeque-1.88.tsv) · [BTreeSet methods](../../bench/btree-order/results/rust-btreeset-1.88.tsv)

| Rust collection | Direct | Limited | Composable | Missing | Unsafe Rust only | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| LinkedList | 11 | 7 | 0 | 0 | 0 | 18 |
| BinaryHeap | 14 | 9 | 0 | 0 | 0 | 23 |
| BTreeMap | 7 | 22 | 1 | 0 | 0 | 30 |
| HashMap | 10 | 21 | 1 | 0 | 1 | 33 |
| HashSet | 9 | 21 | 0 | 0 | 0 | 30 |
| Total | 51 | 80 | 2 | 0 | 1 | 134 |

Lists, hash maps and hash sets expose emptiness through a shared reference. Clearing a list releases disposable elements from front to back, retains both arenas, and leaves the list ready for new pushes. [List ownership histories](../../bench/linked-list/README.md)

Ordered maps expose separate key and value projections. Their yielded references retain the original map independently of the iterator and its clones. Opening or cloning may refuse path storage. [Rust and ownership comparisons](../../bench/btree-iteration/README.md)

A direct operation exposes the behavior through Vive's checked calling convention. A limited operation differs in a property such as the supported key types, the return value, who owns an input while a cursor lives, or allocation behavior. BTreeMap range and shared iteration can refuse while constructing nonempty path stacks. The default hash collections start with zero capacity and allocate backing when a reservation or insertion needs it. The opt-in policy constructors can start with no buckets. Composable means a client can express the indicated behavior with the listed public operations. Missing means the library lacks the operation with the stated semantics. The unsafe Rust row records the unchecked disjoint mutable-lookup API separately from checked multi-key lookup. These counts describe API coverage. Performance measurements and ownership evidence belong to the implementation reports.

The heap exposes shared capacity and a shared slice of its live cells. Clearing releases its elements while retaining that storage. Both reserve variants preserve the original heap on failure and return an ordinary refusal. A client can visit the shared elements in heap order using an index. A double-ended drain transfers original elements and returns the empty heap with its storage on closure. Shrinking keeps the original priority and backing order without another comparison. The retain cursor lends each original resident to the caller and can transfer a rejected value before restoring heap order. [Predicate retention](../../bench/heap-retain/README.md) [Sequence shrink](../../bench/sequence-shrink/README.md) · [Heap implementation](../binary_heap.vive) · [Ownership and allocation checks](../../bench/heap-storage/README.md) · [Drain and recovery](../../bench/heap-drain/README.md)

Maps and sets expose entry capacity through a shared reference. Clearing a map releases each stored pair and retains the bucket allocation. Clearing a set also resets its bucket directory, dense insertion position and free list. Both operations require disposable residents. Maps and sets can reserve additional entries and shrink their backing after construction. All eight rows are limited because the ordinary error exit differs from the Rust API. [Checked hash storage](../../bench/hash-storage/README.md) · [Reserve and shrink](../../bench/hash-resize/README.md)

Hash map and set drains transfer original residents and return the retained table when the caller closes the cursor. Mandatory map values must be explicitly settled. [Drain histories](../../bench/hash-drain/README.md)

Mutable hash-map iterators lend the stored key when requested and permit either in-place edits or replacement of the value. The caller returns the value before advancing or recovering the map. Rust allows mutable references to distinct entries to remain live together. [Mutable map visits](../../bench/map-mut/README.md)

A disjoint hash-map lookup transfers the values at distinct present keys into an ordered projection. Duplicate present keys refuse the whole batch. Repeated missing keys remain ordinary misses. The original map becomes usable when the caller returns the occupied positions. [Simultaneous value edits and owned-key evidence](../../bench/hash-disjoint/README.md)

For example, two nonempty Rust linked lists can append by relinking their nodes. Vive's arena-backed list moves the smaller sequence and can refuse a reserve. In a hash map, `map_insert` keeps the resident pair on a duplicate. A caller that needs Rust's displaced value uses the occupied entry, closes it with the new value and keeps the old one. Hash-set replacement returns the original resident on a hit and the uninserted candidate on a growth refusal. Hash-set algebra returns both inputs on close. Its iterators have exclusive custody even while the caller only reads them. [List implementation](../linked_list.vive) · [Hash map](../owned_hash_map.vive) · [Hash set](../owned_hash_set.vive)

The [generic slice method inventory](SLICE.md) separately covers 109 stable inherent methods on Rust 1.88 `[T]`. Its scope and checked source differ from this five-collection snapshot.

A hash-set filter lends the key at its original slot. The caller can keep it, take ownership, or close the scan early and recover the set. [Predicate filtering](../../bench/hash-filter/README.md)

The opt-in `hash_policy.vive` module gives maps and sets their own builder. Both collections lend it through `hasher`. The checked hash method takes the builder and a borrowed key directly. Rust’s `BuildHasher` creates a fresh hasher and feeds it the key. A refused positive-capacity constructor returns the original builder. [Choosing a hash procedure](../owned-collections.md) · [Policy coverage and performance](../../bench/hash-bound/README.md)
