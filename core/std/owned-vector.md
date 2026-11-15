# Moving owned records through a vector

A vector owns each initialized element until it transfers or disposes of that element. Import [owned_vector.vive](owned_vector.vive), declare your record, and use the same vector procedures for each concrete element type. The [runnable example](../examples/owned-records.vive) stores a `Reading` with a sensor ID and an owned allocation of samples. It pushes the reading, pops it, and returns `42`. Run it with `lake exe vive run examples/owned-records.vive` from `core/`.

```vive
record Reading sensor:word samples:owner
```

The signature of push tells you who holds the record on **both** exits:

```vive
proc vector_push<T> in vec:Vector<T> item:T ok vec err vec item
```

| Operation | Success | Failure |
| --- | --- | --- |
| `vector_insert<T> vec i item` | Moves the item into position `i`, shifting the live suffix right. Inserting at the length appends. | An invalid boundary or refused growth preserves the vector and incoming item. |
| `vector_insert_reserved<T> vec i item` | The same ordered insertion using existing spare capacity; never allocates. | An invalid boundary or full buffer preserves the vector and incoming item. |
| `vector_remove<T> vec i item` | Moves the original resident into the vacant output and shifts the following elements left. | An invalid index leaves the vector unchanged and the output vacant. |
| `vector_swap_remove<T> vec i item` | Moves the original resident out and fills its position with the last element. | An invalid index leaves the vector unchanged and the output vacant. |
| `vector_exchange<T> vec i item` | Exchanges the caller's item with the resident at `i`. | Both remain in their original positions. |
| `vector_swap<T> vec i j` | Exchanges two initialized elements. Equal indices leave the element in place. | An index outside the initialized prefix leaves the vector unchanged. |
| `vector_truncate<T> vec length` | Keeps the first `length` elements and the original capacity. A length at or above the current size succeeds unchanged. | Every valid vector and length succeeds. |
| `vector_clear<T> vec` | Disposes every element in forward order and keeps the allocation for refill. | Every valid vector succeeds. |
| `vector_init<T> vec cap` | Creates an empty vector with the requested capacity. | `vec` stays vacant. |
| `vector_push<T> vec item` | `vec` owns the item; the input slot is vacant. | The caller still owns the original item and the vector keeps its previous contents. |
| `vector_pop<T> vec item` | Moves the last item into the vacant output slot. | The vector was empty; the output stays vacant. |
| `vector_len<T> vec size` | Writes the length into a vacant word argument. | No failure for a live vector. |
| `vector_drop<T> vec` | Destroys the remaining items, then releases the backing allocation. | No failure for a live vector. |

Truncation and clear require elements that can be disposed of implicitly. For elements with outstanding obligations, a consuming iterator transfers each owner to the caller for explicit settlement. [Suffix ownership and timing checks](../bench/vector-truncate/README.md)

Import `vector_resize.vive` to resize with a caller-supplied producer. Opening the edit shrinks a disposable suffix or reserves room for every requested value. The edit reports how many values to produce. Each successful put transfers one owner. Finishing after a producer stops returns the original prefix and every accepted value. [Producer and allocation checks](../bench/vector-resize/README.md)


A bounded drain takes ownership of a vector for a half-open range. Each front or back step transfers one item. After the range is exhausted, `vector_drain_finish_empty` returns the original allocation with its prefix and tail in order. For disposable elements, `vector_drain_close` drops unread items and returns the same vector early. Invalid bounds return the original vector. The checker requires the drain itself to be settled even for word elements. [Bounded drain and ownership examples](../bench/vector-drain/README.md)

`vector_into_slice<T>` and `vector_drain_slice<T>` lend a `slice<T>` through a shared reference to the iterator or drain. After taking the front and back of `[a, b, c, d]`, the view contains `[b, c]`. End all loans before advancing again. The exhausted view has length zero. Native opens use the existing backing and allocate nothing. [Unread views and Rust comparisons](../bench/vector-cursor-slice/README.md)

Import `vector_transfer.vive` to append or split move-only elements. `vector_append<T> receiver donor` appends in order and leaves the donor empty with its original backing. `vector_split_off<T> vec at suffix` returns the suffix and keeps the prefix in the original backing. Both reserve before transferring the first owner. A refused allocation preserves the inputs, including every payload. `vector_reserve<T>` and `vector_reserve_exact<T>` request space relative to the current length. [Transfer and reserve checks](../bench/vector-transfer/README.md)

A procedure declares live and vacant inputs (`item:T` and `item?:T`), and which arguments are live at each return. `pack` moves fields into a nominal record; `unpack` moves them back out. The checker checks generic bodies with `T` abstract, follows both edges of each fallible instruction, and rejects reusing a moved value, duplicating ownership through an aliased call, mismatched record types, or returning with an undisposed owned local. Two records with the same fields are still distinct types. An explicit `drop` destroys record fields in reverse declaration order and buffer elements from back to front.

**Where the code lives.** `Vector<T>` is a source alias for `buffer<T>`. The alias is transparent; a client can also use the checked buffer primitives directly. The library implements growth from zero to four, doubling, overflow refusal, insertion, removal, and destruction. The language supplies typed storage for an initialized prefix, bounds checks, moves, and structural destruction. Only the reachable concrete procedures are emitted as C. Records are stored inline; when the outer allocation grows, moving a record transfers its owned pointer and length without copying the payload. Push takes amortized O(1) element transfers. Pop and swap removal take O(1). Ordered insertion and removal move the following suffix in O(n) worst-case time. An insertion that grows the vector may also relocate the backing allocation.

**Current scope.** The Core CLI selects the typed value checker for a module importing `storage`, directly or through the library. Records and procedures can have multiple parameters. Nested applications are checked and specialize to concrete native layouts. A record can own children of its own type through a buffer, sparse slots or compaction storage, including through a generic record that wraps those descriptors. Inline fields must have finite size and recursive type arguments must reach finitely many specializations. Dropping a recursive store uses no new allocation, and its native traversal stack is independent of the number of descendants. `buffer.borrow` opens a scoped read-only reference to an initialized element. Indexed exchange transfers ownership when an element needs replacement. [Typed references](../bench/read-ref/README.md) · [Generic deques, maps and sets](owned-collections.md)

The [Lean model](../Vive/OwnedStorage.lean) proves that push and pop conserve every owned field and that disposal accounts for the initialized prefix. It does not prove that the checker or generated C refines that model. [Public CLI and native tests](../bench/owned-vector/check.py) separately exercise invalid source, failed growth, payload address stability and exactly-once destruction.

`buffer.exchange vec index item` requires a live item of the buffer's element type. `buffer.swap vec left right` needs two initialized indices. Both instructions have an explicit failure edge, leave length and capacity intact, and perform no allocation or disposal. [Permutation proofs for indexed moves](../Vive/Core/IndexedBuffer.lean) · [Move-only resource traces](../bench/algorithms/indexed.vive)

`buffer.copy_within vec first stop dest` copies the original half-open range to `dest` within the same exclusive buffer. It accepts word, f32 and f64 elements. Both extents must fit even when the range is empty or the positions coincide. On refusal the buffer retains its original contents. On success the native operation copies the element representation, so floating-point payload bits survive overlap. Each reference execution charges one instruction for the primitive. [Range and bit-pattern fixtures](../bench/slice-range-transforms/README.md)

Ordered insertion and removal are ordinary Vive procedures. Insertion exchanges an incoming item through the suffix, then appends the final resident. Removal takes the tail and carries it backward through exchanges until the requested element is returned. Each step writes one resident rather than swapping two cells. These loops use checked typed transfers; the compiler and C runtime have no dedicated insertion/removal operation. The library validates the index before requesting growth. The checker forbids these calls while a reference into the buffer remains live, and removal requires a vacant output. The separate Lean array model proves conservation for the specified edits; the [original-pointer and refusal traces](../bench/vector-shifts/README.md) check the actual library implementation.

Native lowering compiles these loops through the ordinary instruction emitter. The earlier adjacent-loop recognizer substituted a separate C bulk-move algorithm; it has been removed. Historical timings from that compiler do not establish the performance of the current Vive implementation.

For `vive run`, the reference interpreter defaults to 100,000 instructions across all calls and 1,048,576 live owner words plus buffer slots. `--fuel N` changes the instruction limit; exhausting it reports an interpreter error. `--max-elements N` changes the memory budget; exceeding it takes the program’s ordinary allocation-failure edge. `--deny-allocation N` forces that edge at a particular nonempty allocation or growth, counted from zero. For example, `lake exe vive run examples/owned-records.vive --deny-allocation 0` returns `{"status":"err","result":null}`. Native executables use the real allocator and have neither reference limit.

A `compact<T>` cursor can move elements out of a vector one at a time and keep selected items in the original allocation. The checked `compact_finish<T>` procedure transfers unread owners into vacancies until `compact.close` can return the backing vector. Closing an already contiguous cursor needs no element moves. The checker tracks the cursor, local owners and outstanding loans through each exit. [Compaction operations and ownership examples](../bench/vector-compact/README.md)

## Borrowed elements

`vector_get<T>` accepts a `ref<Vector<T>>` and an index. Success returns a `ref<T>` tied to that vector view. An out-of-bounds index returns with the result vacant. The caller can hold several element references at once. Drop them and the vector view before moving or editing the vector. A vector view also supports `buffer.len` and `buffer.capacity`. The same signature rule lets `heap_peek<T>` borrow a maximum through the heap’s private backing vector. [Checked examples and lifetime tests](../bench/borrow-results/README.md)

A vector view can also lend a `slice<T>` covering a half-open interval of initialized elements. Clients may hold overlapping windows and split them at either end. Searching a slice returns a position relative to its start. The vector search functions return absolute positions in the original vector. [Slice operations and tests](../bench/slices/README.md)

Use the retention cursor for stateful read-only predicates or bounded mutable extraction. A mutable visit owns the element until the caller refills or releases its vacancy. [Vector retention and extraction](../bench/vector-extract/README.md)
