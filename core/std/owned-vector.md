# Moving owned records through a vector

Write `import std.vector as v` to use [vectors](vector.vive).
A `v.Vector<T>` is a contiguous sequence of residents. `v.push`
moves an element into the vector, `v.pop` transfers it back to the
caller and `v.get` lends it in place. An element can own other
allocations. Run `./vive api core/std/vector.vive` to list the exports.

Ordinary vector calls propagate refusal to the active handler. Use
`if try` or `match try` to handle it at the call. A primitive such as
`buffer.repeat` or an explicit `invoke` uses `?` for the propagation edge.

The [owned vector module](owned_vector.vive) exports the same
storage, indexed and bulk workers under their `vector_` names.
A specialized library can import the workers it needs directly.

- [Storage](vector_storage.vive) declares `Vector<T>` as an alias for
  `buffer<T>` and supplies construction, capacity changes, lookup, push,
  pop, insertion, truncation and release.
- [Indexed operations](vector_indexed.vive) compare, copy, exchange,
  replace, swap and remove residents.
- [Bulk operations](vector_bulk.vive) write, extend, fill, assign and
  resize the initialized prefix.

## Check an imported vector operation

The [example callers](../tests/integration/tooling/vector.vive) use
`std.vector`. From the repository root, inspect the whole
`offer` procedure.

```sh
./dev coverage core/tests/integration/tooling/vector.vive offer
```

Under `exports[0].proofs.librarySemantics`, `operation` names
`vector.insert`. The result describes when insertion transfers the
offered owner, what refusal returns and how the backing changes.
For `offer`, the bound is $26+4k$ serial Core Reference instructions,
where $k$ counts shifted residents. It includes the caller's
argument setup and return. Native execution and elapsed time are
outside that proof.

Each call to a concrete worker can propose a model. The reader reports
the first one that proves the caller's inputs, exit, result and memory
on every branch. Compare `first_only`, which always inserts at zero even when
its caller supplies another index. It has no `librarySemantics`
result. The same field is absent if a caller ignores a possible
refusal, swaps the splice bounds or has an extra unmodeled input.
Other coverage results remain independent.

The same example includes `copies`, `once` and `filled`. Their
contracts cover construction from a slice and repetition of a
copyable seed. For `once`, the proof uses the actual constant count
in the caller, including the default of one copy. The `overwrite`
caller uses the same instructions to change one of its inputs. It
has no such proof.

The `order` caller checks both index lookups, the generated
comparison of two unsigned words and release of the loans.
`backward` swaps the two indices, so it does not have this proof.
This comparison report is specific to word elements.

The word-vector proof can also follow a caller that returns a status
tag and a zero payload. `put_tag` checks the index before offering
a copy of the word. `add_room` checks for overflow and reserves a
total capacity of length plus the requested count. `total_room`
passes only the count to `buffer.reserve`, so it has no proof of
the additional room.

## Build a short output

[`SmallBuffer<T>`](small_buffer.vive) stores one plain row inline. A larger
reservation allocates a buffer that later calls can reuse. Choose a
copyable row type with a zero initializer. Keep the fields under the
library's control.

<!-- vive:check -->
```vive
import std.small_buffer (EditSmall, SmallBuffer, small_items, small_push_reserved)

methods small_items, small_push_reserved
pub record Interval repr C start width:word derive copy forget

pub fn finish():word
  using rows:SmallBuffer<Interval> := ..0
  rows.small_push_reserved(Interval(5 8))
  expand EditSmall cells rows
    cells[0].width += 1
  prefix := rows.small_items()
  return prefix[0].width
```

`small_push_reserved` appends one row and refuses when full.
`rows.small_assign(src)` replaces the rows from a slice.
`rows.small_fill(n, seed)` writes `n` copies of `seed`. Both keep the
existing rows through reservation and reuse the backing when available.
`small_reserve` takes the total capacity you need and keeps the live rows.
`small_reset` makes room and starts a new, empty sequence. If allocation
fails, both operations leave the live rows unchanged.

`small_items` lends the initialized prefix without copying it. Use
`EditSmall` for a mutable view scoped to its body. The
[allocation failure example](../bench/owned-collections/conformance.vive)
edits rows on both sides of the first allocation.

## Start with a repeated value

Use `buffer.repeat` to initialize a fresh buffer from one copyable value. The element type comes from the buffer. This example creates independently editable counters without a library import.

<!-- vive:check -->
```vive
places: word
pub record Counter value:word derive copy forget

pub fn counters(n:word) -> rows:buffer<Counter>
  buffer.repeat(rows, n, Counter(0))?
```

On success, length and capacity both equal `n`. Zero elements require no storage. Allocation refusal leaves the destination vacant. The count and seed keep their values on both exits, so you can supply read-only inputs directly. Use `buffer.init` to reserve capacity with an empty live prefix.

The caller evaluates the seed once, after reading the count, even for
an empty buffer. A record can grant `derive copy` alone. The caller
releases a temporary seed of that type on both exits. Keep a named
seed under `using` or transfer or dispose of it yourself.

The checked worker initializes the whole prefix after one allocation
request. Native code can request zeroed storage when every scalar
field of the seed has all-zero bits. Other seeds, including negative
zero, take ordinary typed copies. Page allocation depends on the allocator.

The `sourceFramed` certificate connects the supplied count and seed to
the [worker](../Vive/Core/Reference/Library/BufferRepeat/Worker.lean).
It takes three Reference instructions on success and two on refusal.
[Check the last word in a repeated buffer](../tests/integration/place_values/copy_elements.vive).

Write `using rows := v.filled(n, seed)` to infer the element type
from the seed. [vector_filled.vive](vector_filled.vive) supplies just this
constructor. [owned_vector.vive](owned_vector.vive) also supplies the
`Vector<T>` alias and growth operations.

Import [empty_value](empty_value.vive) and write `Zero row Entry` for
`let row:Entry = ..0`. It uses the type’s initializer, including any
field defaults in `derive zero`. Use `Zero lanes u32[16]` to create
sixteen zeroes. The new local follows the usual move and drop rules.

When the final size is known, `v.grow_to(edit rows, stop, seed)`
preserves the live prefix and fills any new cells with `seed`. If
`stop` exceeds capacity, the call reserves exactly `stop` cells.
A shorter request preserves the current length.
`v.resize_exact(edit rows, stop, seed)` uses the same allocation policy
and also truncates a longer vector. To grow geometrically, use
`v.resize_copy(edit rows, stop, seed)`. Both fill the added suffix with
copies, retain spare capacity and leave the original seed available.
The [`fit_tag` caller](../tests/integration/tooling/vector.vive)
returns immediately if the length already matches. Otherwise it
reports the outcome of exact resizing. Its checked operation is
`vector.resize_exact`.

Use `expand v.EnsureLength rows stop seed` before an indexed write. When the
vector is shorter than `stop`, it reserves once and fills the new cells
with the seed. It preserves the live prefix and can leave spare capacity,
including on the first allocation. The seed defaults to `0`. For records,
supply a copyable seed such as `(Entry(..0))`.

<!-- vive:check -->
```vive
import std.vector as v

pub fn increment(edit counts:v.Vector<word>, index:word)
  expand v.EnsureLength counts (index + 1)
  counts[index]++
```

The [record example](tests/collections/intervals.vive) calls both
policies through `std.vector` and fills a wrapped ring with
`std.deque.resize_copy`. An allocation refusal leaves all residents
and the seed untouched. Shrinking requires disposable elements.

The [resize protocols](sequence_resize.vive) also use geometric growth.
Pass the target length by value.
Use `vector_resize` when each new element needs an independent clone
of an owned seed. When more than one destination remains,
`resize_clone_seed(&growth)` lends the seed. Construct an independent
`item`, end the loan and offer the clone with
`vector_resize_clone_put(edit growth, move item)`.
Once one destination remains, `vector_resize_last(move growth)`
moves the original seed and returns the vector. If no growth was needed
or production stops early, `resize_clone_cancel(move growth)` returns
both the partial vector and the unspent seed.

The [producer opening](../Vive/Core/Reference/Library/Collection/Producer/Model.lean)
models the exact quota, capacity, release order and allocation history.
For a vector with length at most capacity and capacity below $2^{64}$,
`vector_resize_with` takes at most $\max(12,8+r)+3k$ Reference steps.
Here $r$ is the selected reserve worker's constant bound and $k$ counts
discarded residents. The seeded opening adds eight steps.
The [step models](../Vive/Core/Reference/Library/Collection/Producer/Steps.lean)
cover any offered resident. A refused put keeps the pending vector,
quota and offered resident intact. Each accepted put decrements the quota
and transfers exactly one resident. The selected vector workers take
at most nine steps for a put, seven for the final move, four for a seed
loan and two for finish or cancellation.

After reserving storage, call `v.extend_to(edit rows, stop, seed)`
to fill the uninitialized suffix up to length `stop` with copies of
`seed`. If the buffer is already that long, it stays unchanged. If
`stop` exceeds capacity, the call refuses before writing. It never
reallocates or truncates the buffer. A record seed needs `derive copy`.
The [Reference contract](../Vive/Core/Reference/Library/BufferRepeat/Fill.lean)
takes two instructions on either exit when length is at most capacity,
both below $2^{64}$. One instruction can write many elements.
A loop of individual `buffer.put` operations keeps every successful append.

For the same length and capacity assumptions, the
[resize model](../Vive/Core/Reference/Library/BufferRepeat/Resize/Model.lean)
specifies the resulting items, capacity, seed and memory on each exit.
Let $k$ count added or removed residents. The Reference bounds are
$5$ for `vector_grow_to` and $9+3k$ for `vector_resize_exact`.
With the standard reserve worker, `vector_resize_copy` takes at most
$24+3k$ instructions. [Truncation](../Vive/Core/Reference/Library/Compaction/Truncate.lean)
releases the suffix in order within $4+3k$ steps. Clearing delegates
to truncation at zero and takes at most $7+3k$. These bounds apply to
the checked workers matched by the proof, including their calls.

When the input gives a total length, import [acquire.vive](acquire.vive)
and use `expand ReserveTo rows stop` before `v.extend_to`.
This keeps the live prefix intact. It reuses capacity when possible.
The first allocation fits `stop` exactly. Later requests use the larger
of `stop` and twice the old capacity, or `stop` if doubling overflows.
Allocation refusal follows the caller’s failure path.

For `slots<T>`, use `expand ReserveSlots rows stop` with the same
growth policy. The capacity covers indices below `stop`. Every existing
item stays at its index, and empty slots remain vacant.

Both operations read the requested length once, before resizing. For
example, `expand ReserveTo(rows, rows[1].stamp + 2)` checks the sum
at the width of `stamp` and widens the result to `word`.

When you have a sparse key, use `rows.state_reserve_index(key)` from
[`slot_state`](slot_state.vive). It checks `key + 1` even in a caller
with wrapping arithmetic. You can [reserve before constructing a
resident](../tests/integration/allocators/pins.vive).

## Copy a typed slice

With `import std.vector as v`, use `v.from_slice` for a fresh copy.
The [constructor](vector_from_slice.vive) and the other operations
below infer the copyable element type from the source.

| What you need | Call |
|---|---|
| A fresh buffer with exactly enough room | `saved := v.from_slice(rows[first,count])` |
| Several copies in one fresh buffer | `tiled := v.from_slice(src, copies)` |
| A longer vector with the old prefix intact | `v.extend(edit data, more)` |
| Replace the live contents, reusing existing capacity | `v.assign(edit data, saved[0,saved.len])` |

The copy count defaults to one. If the length times the count exceeds
$2^{64}-1$, `v.from_slice` refuses before allocation. A zero count or an empty source
requests zero capacity. The [Reference contract](../Vive/Core/Reference/Library/Collection/Cloning/Repeat/Reader.lean)
checks the selected worker against the ordered concatenation of whole
copies. The worker appends one-element slices directly. For wider slices
it copies the source once, then doubles the initialized prefix in
[at most 64 rounds](../Vive/Core/Reference/Library/Collection/Cloning/Repeat/Model.lean).
The final round copies just enough to reach the requested length.

To collect rows of different lengths in a `v.Vector<v.Vector<T>>`, use
`v.push_slice(edit rows, src)`. It appends an owned copy of
the slice and grows the outer vector as needed. Later changes to
the source leave the saved row alone. On refusal the previous rows
survive and the new allocation is released.

For length at most capacity and both capacity and source length below
$2^{64}$, the selected Reference contracts account for allocation and
cleanup on both exits. [Extension](../Vive/Core/Reference/Library/Collection/Dense/Batch/Extend.lean)
takes at most 19 steps and [saving one row](../Vive/Core/Reference/Library/Collection/Dense/Batch/Rows.lean)
at most 37. [Assignment](../Vive/Core/Reference/Library/Collection/Dense/Batch/Assign.lean)
takes at most $14+3k$ for $k$ cleared residents. The machine counts
a bulk copy as one step regardless of the number of values copied.

To join a slice of those vectors, import `slice_join_copy` from
[`std.slice_join`](slice_join.vive) and call `joined := slice_join_copy(rows[..], sep)`.
Each pair of adjacent rows gets a copy of `sep`, even if either row is empty.
Use an empty separator for concatenation. The worker checks the total length
before reserving the exact capacity. The [Reference contract](../Vive/Core/Reference/Library/Collection/Joining/Copy/Reader.lean)
covers both complete rows and a result consisting only of separators. For
residents that require independent clones, use the [join cursor](../bench/slice-join/README.md).

If allocation fails, the destination keeps its previous contents.
Assigning an empty slice clears the vector. Assignment also requires
permission to forget the old elements. The source must borrow a
different owner. Use [vector_extend_copy_within](vector_extend_within.vive)
to duplicate part of the same buffer. For an owned element, start
`vector_extend_from_within(move rows, first, stop)` and read the
next original with `vector_extend_within_source(&growth)`. Each
accepted clone advances the source toward the original stop.
For a separate source slice use the [clone cursor](slice_clone.vive).
Pass the same shared slice to `slice_to_vec(src)` and each
`slice_clone_next(src, move scan)`. Each visit lends one original.
To update an existing mutable slice, call
`slice_clone_from_by(edit dest, src, edit policy)`. A
[clone provider](slice_clone_by.vive) can edit the policy and destination
resident while it reads the source resident.

## Copy bytes into a fresh buffer

Import [byte_buffer.vive](byte_buffer.vive), or add `byte_buffer` to the
standard modules in your package. Use `data := byte_buffer_copy(src)`
for a whole byte view. To copy a window, write
`data := byte_buffer_copy(src[offset,count])`. The result owns its
storage and has length and capacity equal to the number of bytes copied.
It stays valid after the source loan ends.

Use `data := byte_buffer_zeroed(size)` to allocate and initialize
`size` bytes with `buffer.repeat`. The function reads `size` without
changing it. If you already have the bytes, copying them directly
avoids initializing the buffer twice.

For a large, sparsely used buffer, check the native build flags.
The default allocator can leave zero pages untouched until you write
to them. With [extra payload alignment](../tests/integration/allocators/README.md#align-a-fresh-payload),
an allocation that uses `aligned_alloc` must clear every byte immediately.
Measure first use and page faults before enabling this option across a package.

## Split and rejoin a vector

Append and split use the same ordered transfer model for words and
move-only owners. The [caller examples](../tests/integration/tooling/vector.vive)
use two reply formats. `join_tag` returns `0,0` on success or `1,0`
on refusal. `cut_reply` returns `Got` with the owned suffix or
`Miss(0)`. Run `./vive coverage core/tests/integration/tooling/vector.vive cut_reply`
to check the tag, payload, surviving owner and allocation state.

Read `exports[0].proofs.librarySemantics`. For a transfer or edit
with a tagged reply, `model` names the underlying operation. The
first claim describes how the **caller** returns each modeled outcome.
The remaining claims describe the operation before the
[reply is encoded](../Vive/Core/Reference/Library/Collection/Dense/Edit/Reply.lean).
For example, insertion consumes the offer on success. The caller
`put_tag` inserts a copy of its word and keeps the original argument.
The proof covers the whole caller and its final Reference memory.
A fixed bound appears in `counts.maxReferenceInstructions`. A bound
that depends on the input appears in `referenceInstructionBound`.

For a length query, `packed_size` returns tag 0 and the count in an
ordinary record. `maybe_size` returns `Some`, which uses tag 1.
Changing the record tag to 1 in `inverted_size` loses the proof.

Use `make_owners`, `reserve_owners`, `join_owners` and `cut_owners`
for the move-only cases. The proof tracks each resident and the exact allocation
history. `hide_tag` reports success when append refuses. `wrong_donor`
exchanges the two owners. Neither has a proof of the requested transfer.

`v.split_off` reads the cut position and returns an owned
suffix. The position can be a literal or a shared input. An index
beyond the length or a refused allocation leaves the vector intact.
`v.append` moves the suffix back in order and retains the emptied donor's
capacity. If growth fails, both vectors retain all their elements.

<!-- vive:check -->
```vive
import std.vector as v

pub fn main():word
  using items := v.init<word>(2)
  v.push(edit items, 11)
  v.push(edit items, 23)
  using tail := v.split_off(edit items, 1)
  v.append(edit items, edit tail)
  guard tail.len == 0
  return items[1]
```

## Append or overwrite a range

To append a byte view to an existing `buffer<u8>`, use
`v.extend_bytes(edit data, src)`. It reserves room once, using
the vector's growth policy. An empty view leaves the buffer unchanged.
If growth fails, the original bytes and length survive.

Use `v.extend_bytes_reserved(edit data, src)` to append without
allocating. An exact fit succeeds. If the view exceeds the remaining
capacity, the call refuses before changing any bytes or the length.

To overwrite a run of elements without allocating, use
`v.write_reserved(edit dst, at, src)` with a `T[]`.
Elements must support copying and forgetting. For a `bytes` source,
use `v.write_bytes_reserved(edit dst, at, src)`. To repeat a value,
use `v.fill_reserved(edit dst, at, count, value)`.

The write can start anywhere from zero through the current length.
It keeps the existing suffix if the range ends inside the vector.
If the range runs past the end, it extends the vector up to
`at + src.len` for a copy or `at + count` for a fill. A gap,
an overflowing end or insufficient capacity leaves the vector
unchanged. A slice used as the source must come from distinct storage.

The [typed slice write model](../Vive/Core/Reference/Library/Collection/Dense/Batch/Window.lean)
uses the mathematical sum of the index and slice length. Its
selected Reference bound is $20+3k$ for $k$ residents discarded
when the write extends the vector. An in-place or refused write
discards none.

The [byte append model](../Vive/Core/Reference/Library/ByteCopy/Append/Model.lean)
covers both growth and the reserved path. Their selected Reference
bounds are $21+6n$ and $9+6n$, respectively, for $n$ bytes appended.
The [byte write model](../Vive/Core/Reference/Library/ByteCopy/Write/Model.lean)
restores the exact memory after a temporary loan. It assumes a backed
source and no vacant trailing region. Its bound is $29+8(n+k)$ for $n$
bytes written and $k$ residents trimmed on extension. Both counts are
zero on refusal.

Run `./dev coverage core/tests/integration/tooling/vector.vive put_bytes`
to check a caller that forwards the write and its status. The contract
includes the byte copies, the surviving prefix and suffix, trimmed
residents and the release of the writable view. The `ignore_bytes`
example has no such proof because it reports success even on refusal.

Starting with four live bytes `abcd` and capacity six,
`v.write_bytes_reserved(edit data, 2, "xyz")` yields `abxyz`.
Filling two positions at index one with `u8(33)` then yields `a!!yz`.
[Run the copy and fill examples](tests/byte_buffer/main.vive).

When a fill crosses the old end, the worker checks capacity before
discarding the covered suffix. The [fill model](../Vive/Core/Reference/Library/BufferRepeat/Overwrite/Model.lean)
accounts for that disposal. The selected worker takes at most $17+3n$
Reference instructions for $n$ elements filled. A refusal writes
nothing and takes at most 17 instructions. The [native fill certificate](../design/checked-declarations.md#what-does-the-native-plan-preserve)
starts at the range write after any disposal. The
[vector fill benchmark](../../benchmarks/cases/stdlib/vectors/std_vector_fill/README.md)
measures native writes to initialized storage and the reserved tail.

## Follow one record through both exits

After [building Core](../README.md#try-it), run the [sensor example](../examples/owned-records.vive) from the repository root.

```sh
./vive run core/examples/owned-records.vive
./vive run core/examples/owned-records.vive --deny-allocation 1
```

The first command prints `{"status":"ok","result":42}`. The program packs a sensor ID of `7` and an allocation holding `35` into a `Reading`. It pushes the record, pops it, unpacks the fields and adds the sample to the ID. Pushing and popping move the sample allocation with the record.

The second command prints `{"status":"err","result":null}`. The vector starts with zero capacity. The sample takes allocation attempt `0`, and the first push needs attempt `1` to grow the vector. The client's branch at the push shows who owns the reading on refusal.

```vive
call vector_push<Reading> readings entry -> pop drop_entry
```

On `pop` the vector holds the record and `entry` is vacant. On `drop_entry` the caller still holds `entry` and the empty vector. That path drops the record and then the vector. A caller that wants to retry can reuse both. The procedure declaration expresses this as `edit vec take item ! item`. `edit` keeps the vector live across the call, `take` transfers the item on success and `! item` gives it back on refusal. In a Core `proc`, `item:T` denotes a live input and `item?:T` a vacant slot.

The [reference runner](../Vive/Compiler/HostCall/Command.lean) counts nonempty allocations and growth requests from zero. Use `--deny-allocation 0` to refuse the sample itself. `--max-elements N` changes the reference memory budget, which defaults to 1,048,576 live owner words and storage slots. Exceeding it takes the program's allocation-refusal edge. `--fuel N` changes the instruction budget, which defaults to 100,000 across calls. Exhaustion there reports an interpreter error. Native executables use the host allocator.

## Choose an edit

Pass lengths and indices by value. For example,
`v.exchange(edit values, i + 1, edit item)` exchanges two live
items. `v.truncate(edit values, n + 1)` keeps the requested prefix.

A vector holds an initialized prefix of length `len` in a buffer of at least that capacity. Insertion accepts an index through `len`, inclusive. Reading, removing or replacing a resident requires an index below `len`. An insertion takes a live input item. A removal writes to a vacant output.

| Operation | Success | Refusal |
| --- | --- | --- |
| `v.init` | Create an empty vector with the requested capacity. | The vector slot stays vacant. |
| `v.push` / `v.pop` | Move an item into the last position or take the last resident out. | Growth refusal preserves both the vector and incoming item. Popping an empty vector leaves the output vacant. |
| `v.push_reserved` | Append one item without growing the buffer. | A full buffer keeps its contents and returns the item. |
| `v.insert` / `v.insert_reserved` | Shift the suffix right and move the item into its position. The reserved form uses existing capacity. | An invalid boundary, refused growth or full reserved buffer preserves both inputs. |
| `v.remove` / `v.swap_remove` | Return the indexed resident. Ordered removal shifts the suffix left. Swap removal fills the vacancy with the last resident. | An invalid index preserves the vector and leaves the output vacant. |
| `v.exchange` / `v.swap` | Exchange a resident with a live caller item, or exchange two residents. Swapping a position with itself succeeds. | Invalid indices preserve the inputs. |
| `v.replace` | Copy in the item and return the previous resident in a fresh result. Retain the original item, length and capacity. | An invalid index leaves the inputs unchanged and the result vacant. |
| `v.truncate` / `v.clear` | Dispose of the suffix from front to back and retain capacity. Clear truncates to zero. A requested length at or above `len` retains all elements. | Always succeeds for disposable elements. |
| `v.drop` / `v.release_empty` | Drop disposable residents from back to front and free storage, or release an already empty vector. | Empty-only release returns a populated vector to the caller. |

The [indexed access proof](../Vive/Core/Reference/Library/Collection/Indexed.lean)
covers callers that check `i < xs.len` or refuse when `xs.len <= i`.
For lengths below $2^{64}$, both checks select the same live residents.
See [`inspect_owner`, `copied_word` and `exchange_owner`](../tests/integration/tooling/vector.vive)
for a loan, a copy and an exchange. Each proof follows the same index
through the call and both exits. `wrong_index` checks `i` but reads
position zero, so it has no proof of borrowing item `i`.

A shared vector can also lend with `&xs[i]` or copy with `xs[i]`.
The same reports cover these direct reads and [slice reads](../bench/slices/README.md#check-a-slice-caller).
For a caller returning a status and word or a sum, the `get` claim
specifies which payload accompanies each tag. Its constant bound is
`counts.maxReferenceInstructions`.

The checked `vector_drop` worker delegates to recursive buffer disposal.
The [Reference release model](../Vive/Core/Reference/ReleaseProof.lean)
visits residents from last to first and releases each one’s children before
its backing. One `drop` step can therefore release many allocations.

The [single-slot and swap](../Vive/Core/Reference/Library/WordVector/Edit/Model.lean)
and [ordered removal](../Vive/Core/Reference/Library/Collection/Dense/Edit/Model.lean)
models track the transferred resident and the surviving sequence, including
nested owners. The selected Reference bounds are 2 steps for a pop or
swap, 6 for swap removal and $10+2k$ for ordered removal with $k$
survivors after the removed index. Refusal changes no resident or memory.

[Example callers](../tests/integration/tooling/vector.vive) can check the
index before invoking `v.remove`. On success, `take_tag` returns the
removed word beside a zero status. `take_owner` moves the removed owner
into the first arm of `Pick<owner>`. The second arm carries zero on
refusal. `skip_output` discards the removed word, so it has no proof
of returning that word. `limit_owners` retains the prefix and accounts
for disposal of each removed resident.

The same replies can carry the result of `v.pop` or `v.swap_remove`.
A caller can also check the index and return the transferred word on
success. See `checked_word` for removal and `previous_word` for replacement.
`swap_out` checks its index and returns the removed owner directly.
`replace_tag` returns the displaced word. `hide_word` returns the incoming
word, so its proof is absent. `swap_owners` checks both indices.
`first_check` checks only the first and hides any refusal by the worker.
It has no proof that the swap succeeded. Disposing of a vector releases
both its backing and any resources owned by the live residents.

The [replacement model](../Vive/Core/Reference/Library/Collection/Replacement.lean)
also covers a copied record. The [`displaced` caller](../tests/integration/tooling/vector.vive)
keeps its incoming pair, returning the old pair in `Some` on success
and `None` if the index is out of range. Its proof uses
`Sequence.exchange_exact` for the worker and `Adapter.Implementation.executes`
for the selected caller, including the extra return instructions.
For an owning item, [`trade`](../tests/integration/tooling/vector.vive)
uses `exchange` and moves the item into the reply on both exits.
Success returns the displaced owner in `Ok`. An invalid index returns
the incoming owner in `Err` with the original vector unchanged.

The [offer proof](../Vive/Core/Reference/Library/Collection/Dense/Insert/Indexed.lean)
also tracks what happens to the incoming item. In `put_owner`, success
moves it into the vector and returns `Stored(0)`. If the index exceeds
the length or the reservation refuses, the original owner moves into
`Rejected`. The offer slot is vacant in both cases. The
[capacity proof](../Vive/Core/Reference/Library/Collection/Dense/Insert/Room.lean)
follows the selected growth and reservation steps. Spare capacity and a
doubling that overflows a word both bypass the allocator. `try_owner` uses
the same replies and refuses a full vector without allocating. In `offer_pair`,
`val x` keeps the original pair and supplies a copy. The caller returns
`(0, 0)` on success and `(1, 0)` on refusal.

A lookup, removal, initialization or split can return [`Option<T>`](option.vive).
The [construction proof](../Vive/Core/Reference/Library/WordVector/Capacity/Init.lean)
checks the same allocation request for a fresh owner slot and a typed
reply. A zero capacity succeeds without an allocation attempt.
In `choose_owner` a successful removal moves the owner into `Some`.
In `choose_pair` the result holds a copy from a shared slice. The
caller proof checks that tag 1 carries the item. An invalid index
returns `None` (tag 0 alone) with the original input unchanged.
At the end of the vector, `choose_tail` returns `Some` with an empty
suffix. A cut beyond the end returns `None` before allocation.
In `rejected`, `Some` carries the owner the vector could not accept.
`None` means the vector owns it.

For operations that return only a status, the [caller proof](../Vive/Core/Reference/Library/Collection/Dense/Edit/Reply.lean)
also accepts `Ok(0)` and `Err(0)`, or `Some(0)` and `None`.
These cover reserve, shrink, swap, exchange, append, clear, truncate,
drop and resizing from a copyable seed. In [`seeded`](../tests/integration/tooling/vector.vive)
success retains up to `n` existing pairs and fills any new slots
with copies of the seed. On refusal the vector stays intact.
`Err(0)` and `Some(0)` have the same representation.
The reader checks the payload widths of the declared alternatives
and the value the selected instructions actually return.

For length at most capacity, both below $2^{64}$, the
[reserved insertion model](../Vive/Core/Reference/Library/Collection/Dense/Insert/Model.lean)
specifies the exact resulting sequence and tracks the offered item on both
exits. Reserved push takes at most two Reference steps. Reserved insertion
takes at most $8+4k$ for $k$ shifted residents. Both leave memory unchanged.
The [ordinary operations](../Vive/Core/Reference/Library/Collection/Dense/Insert/Growth.lean)
also account for any capacity request. An invalid insertion index refuses
before allocation. Their selected Reference bounds are $14$ for push and
$24+4k$ for insertion.

Use `v.release_empty` after taking all elements that require explicit settlement.
In [`leftover`](../tests/integration/tooling/vector.vive), `None` means
the empty backing was freed. `Some` transfers the populated vector back
to the caller. Checking for live items first preserves both outcomes
when the length fits in a word. The [release proof](../Vive/Core/Reference/Library/Collection/Laws/Handle.lean)
covers a result carrying `Ok(0)` or `Err(move xs)`.

A record's implicit destructor drops its fields in reverse declaration order. [Disposal and suffix checks](../bench/vector-truncate/README.md)

In a [batch of pinned windows](../tests/integration/allocators/pins.vive),
each iteration can append a new record directly.

```vive
v.push_reserved(edit windows, Window<word>(claim(i % 2), 7))
```

If `claim` refuses, the push never runs. If the buffer fills, the
caller disposes of the temporary window before propagating the
refusal. To keep the window for a retry, name it first and pass
`move window` to a call with a refusal handler.

## Exchange two live values

Import [swap.vive](swap.vive) or add `"swap"` to the standard modules
in a package. `swap(edit left right)` exchanges two distinct places
of the same type. Each must allow a move. No value is copied, allocated
or disposed of by the swap. The [linked list](linked_list.vive) uses
it to exchange entire lists, including their owned storage.

The [vector](stable_sort.vive) and [slice](slice_stable_by.vive) merge
sorts use `expand Swap p q tmp` with a vacant scratch place of
the same type. The fragment and `swap` share one implementation.
Expanding it keeps the three moves visible to the independent sort proofs.

Use `swap(edit rows[i].child next)` to install a new owner. On
success, `next` holds the previous child. An invalid index leaves
`next` and the collection unchanged. If disposing of that child can
reenter the same collection, return it and end the edit before
disposal. Read the slot again afterward because the destructor may
have replaced it. Use `v.swap` for two indices of the same vector.

## Order live elements

`order = v.compare_at(&vec, a, b)` compares the two residents
and returns 0 for less, 1 for equal or 2 for greater. If either index
is out of bounds, the call refuses and leaves the previous order intact.
Use `:=` to bind a new result. The [qualified example](tests/collections/intervals.vive)
compares residents while two item loans are live.

In a physical frame, pass a vacant output slot. When migrating a
`vector_order_at` frame with a live result, pass a fresh slot to
`vector_compare_at` and copy its result into the old slot on success.
Logical calls with a trailing `edit order` migrate to the assignment above.

Import [vector_sort](vector_sort.vive) for `vector_sort_unstable(edit vec)`.
The sort works in place and may reorder equal elements. Import
[order_statistics](order_statistics.vive) if you also need
`vector_select_nth(edit vec, n)`. Selection places the element of
zero-based rank `n` at that index. Elements on either side need not
be sorted. Both imports use the same vector type and ordering.

For key-value rows, [stable_sort](stable_sort.vive) provides
`vector_stable_sort_by_key(edit rows)`. To keep the rows in place,
use `using p := vector_key_permutation(rows)`. Each `p[i]` is the
original position of the row that belongs at sorted position `i`.

The vector and [slice](slice_stable_by.vive) sorters share three fragments
from this module. `expand IndexedPlan ..` starts with live word owners `p` and
`q`, each with room for `n > 0` indices. It fills `p` with the original
positions. Its body merges adjacent runs from `p` to `q` at the
bounds `first`, `middle` and `end`. After each pass the owners swap.
On success `p` holds the permutation. If a merge refuses, both owners are
live when its refusal handler runs. Their positions and contents may have changed.

`expand IndexedMerge ..` merges sorted runs
`src[first..middle]` and `src[middle..end]` into the corresponding
range of `dst`. Its body compares the original positions `left` and
`right` and writes 0, 1 or 2 to the live word `order`. Ties go left.
A refused comparison can leave a partially written range in `dst`.
`expand IndexedPermute buffer.swap vec ..` applies a permutation
`p` of the first `n` positions, then leaves `p[i] == i` for each
of those positions. A slice sorter supplies `slice.swap` and its child.

## Borrowed elements

`vector_get` takes a `&Vector<T>` and an index. It returns a `&T` tied to that view, or refuses with the item slot vacant. Several item references can coexist. End all loans and the vector view before editing or moving the vector. `vector_len`, `vector_is_empty` and `vector_capacity` inspect the same shared view. The empty test returns `bool`. With `import std.vector as v`, write `if v.is_empty(xs)`. To pass an integer flag to a generic worker, use `word(v.is_empty(xs))`. The same lifetime rule lets `heap_peek` lend the maximum from its private vector. [Borrowed results and lifetime checks](../bench/borrow-results/README.md)

For a borrowed vector of any element type, `vive coverage` can certify
a selected caller that returns the count, capacity or empty flag as a
word, a pair of words `(0, value)`, `Ok(value)` or `Some(value)`. The [plain](../Vive/Core/Reference/Library/Collection/Handle.lean)
and [tagged](../Vive/Core/Reference/Library/Collection/Dense/Query.lean)
contracts retain the shared view and all Reference memory. Both length and
capacity must be representable as words. See the
[caller examples](../tests/integration/tooling/vector.vive).

For a checked word scan such as
[`first_match`](../tests/integration/tooling/vector.vive), the
[search proof](../Vive/Core/Reference/Library/WordVector/Find/Kernel.lean)
tracks the index up to the first match and proves that the checked
increment stays in range. On exhaustion it returns
`None`. The bound counts preceding words, so an absent key costs
one iteration per live word. The same proof checks a result that
carries the index, or a Boolean as in `has_word`.

Use `xs[i]` for a copy, or call `vector_copy_at(&xs, i)` to handle refusal.
The [record example](tests/collections/intervals.vive) imports `std.vector as vec`,
saves `vec.copy_at(&joined, 2)` and returns the displaced row from
`vec.replace(edit joined, 1, saved)`. Both operations require a copyable
element. The saved and displaced rows remain independent of further edits.

A `slice<T>` borrows a half-open interval. You can hold overlapping windows and split them at either end. [`slice_find(vec[..], &key)`](slice_match.vive) returns the first matching position or `None`, in any order. On a subrange the index is relative to that window. For sorted data, `import std.vector_search (vector_binary_search)` is enough. The [search](vector_search.vive) accepts `&buffer<T>` and returns an index in the original vector and a found flag. For a walk from either end, open `vector_iter` on the shared view and pass that view to each step. [Typed slices](../bench/slices/README.md) · [Borrowed iteration](borrowed-iteration.md)

## Move or replace a range

Use `v.reverse(edit rows, first, end)` to reverse the half-open
interval `[first, end)`. Use `v.rotate(edit rows, first, middle, end)`
to put `[middle, end)` before `[first, middle)` without changing the
order within either half. Both [operations](rearrange.vive) work on
move-only residents. Invalid bounds preserve the whole vector.
The [interval example](tests/collections/intervals.vive) uses both.

| Task | How to finish | Source and checks |
| --- | --- | --- |
| Reserve or shrink | `v.reserve` and `v.reserve_exact` take an **additional** element count. `v.shrink_to` takes a capacity floor and `v.shrink_to_fit` targets the current length. Refused allocation preserves every resident. | [Reserve and shrink](owned_vector.vive) · [Shrink checks](../bench/sequence-shrink/README.md) |
| [Append or split](#split-and-rejoin-a-vector) | `vector_append` leaves the donor empty with its backing. `vector_split_off` retains the prefix in place and returns the suffix. Both reserve the destination before moving the first element. | [Transfer](vector_transfer.vive) · [Refusal checks](../bench/vector-transfer/README.md) |
| Resize with a producer | `vector_resize_with` truncates a disposable suffix or reserves for the target length. `vector_resize_put` moves one item and reports how many remain. `vector_resize_finish` recovers the vector with every completed put if production stops early. | [Resize](vector_resize.vive) · [Producer checks](../bench/vector-resize/README.md) |
| Consume both ends | `vector_into_iter` takes the vector. Each `vector_into_next` or `vector_into_next_back` transfers one owner. `vector_into_remaining` recovers unread elements in order. `vector_into_release_empty` frees exhausted storage. | [Consuming iterator](vector_into_iter.vive) · [Checks](../bench/vector-iteration/README.md) |
| Drain an interval | `vector_drain` takes the vector for `[first, end)`. Take from either end, then `vector_drain_finish_empty` returns the original allocation with survivors in order. `vector_drain_close` drops unread disposable items for an early finish. `vector_drain_discard` also releases the survivors and backing. Invalid bounds return the vector. Settle every successful drain, even for words. | [Drain](vector_into_iter.vive) · [Ownership checks](../bench/vector-drain/README.md) |
| Replace an interval | `vector_splice` also takes a replacement vector. `vector_splice_len(&splice)` counts the displaced elements left to take. Then use `vector_splice_finish_empty`, or `vector_splice_close` for disposable elements. Invalid bounds or refused growth return both vectors. | [Splice](vector_splice.vive) · [Checks](../bench/vector-splice/README.md) |
| Filter or edit in place | `vector_retain` scans the whole vector. `vector_extract_if(move rows, first, end)` selects an interval. Read the next item with `vector_retain_probe(&scan)`, or take the item and a visit. Refill or omit the item before advancing. `vector_retain_finish` recovers the prefix, retained items and unread suffix. | [Retention](vector_retain.vive) · [Extraction checks](../bench/vector-extract/README.md) |

Read the remaining count with `vector_into_len(&iter)` or `vector_drain_len(&drain)`. The same shared view can lend the unread interval with `vector_into_slice(view)` or `vector_drain_slice(view)`. The [qualified example](tests/collections/intervals.vive) counts while the slice is live. After taking both ends of `[a, b, c, d]`, the slice contains `[b, c]`. It becomes empty after exhaustion. End the loan before advancing again. Native code opens the view over the existing storage. [Unread views](../bench/vector-cursor-slice/README.md)

The consuming iterator has a checked contract for all seven operations.
For any sequence of front and back requests, the front replies, remaining
slice and reversed back replies reconstruct the original vector. Each
request succeeds until exhaustion. Each subsequent request refuses with
the iterator intact. At every prefix a caller can recover the remaining
vector with its capacity, or try to release it. Release refunds the capacity
when the iterator is empty and returns the iterator on refusal. From
`proofs/lean`, run `lake env lean --run tools/CoreLibrary.lean ../../core/std/vector_into_iter.vive`
to see the contracts for the selected library bodies.
[Session theorem](../../proofs/lean/ViveProofs/Libraries/Authored/ConsumingVector.lean) · [Endpoint order](../Vive/Core/Reference/Library/VectorInto/Journal.lean)

The drain contract covers eight operations for a selected element type.
Opening [first, end) rotates its elements behind the surviving prefix and
suffix. At any point, the front replies, borrowed interval and reversed
back replies reconstruct the selected elements. The kept residents are
exactly the original prefix followed by the suffix. Finishing an empty
drain recovers those residents with their original capacity. Closing a
drain of disposable elements also runs their releases in order from the
unread front. `vec.drain_discard(move drain)` through `std.vector` then
drops the recovered vector. Residents already taken from the drain remain
with the caller, as this [held owner](tests/collections/drains.vive) shows.
The same library command checks the bounds, returned slots
and memory effects in the selected Core bodies. Reversal checks
the endpoints, then exchanges pairs from the outside in. It
preserves the backing and every resident outside the interval.
Empty intervals and singletons need no exchange. Pass
`../../core/std/rearrange.vive` to check reversal and rotation separately.
[Drain session](../../proofs/lean/ViveProofs/Libraries/Authored/DrainingVector.lean) · [Three reversals](../Vive/Core/Reference/Library/Rearrange/RotateCalls.lean) · [Destruction order](../Vive/Core/Reference/Library/VectorDrain/Close.lean)

Splicing replaces the interval with the donor in order. Opening reserves
room for any increase in length before moving a resident. Invalid bounds,
capacity overflow or refused growth return both inputs intact. Only a
refused allocation request increments the attempt count on failure.

Use `vector_splice_next` or `vector_splice_next_back` to take displaced
residents. If any remain, `vector_splice_finish_empty` refuses and
returns the splice unchanged. If the elements are disposable,
`vector_splice_close` drops the unread residents from front to back.
Both successful paths free the donor's former backing without another
allocation request. The [checked Core session](../../proofs/lean/ViveProofs/Libraries/Authored/SplicingVector.lean)
covers all six operations. After any sequence of endpoint requests,
the front replies, unread interval and reversed back replies reconstruct
the original interval. The [opening contract](../Vive/Core/Reference/Library/VectorSplice/Plan.lean)
tracks both allocations, whether the replacement is already installed or
will be inserted on finish.
Run `./vive coverage core/std/vector_splice.vive vector_splice` to see
the generic Reference guarantee and its bound in the combined input length.

When a nonempty interval leaves a suffix and the donor has at least
as many elements as the interval, opening exchanges the residents at each valid
index. The donor holds the displaced items. Opening then inserts any
surplus before the original suffix. For a shorter donor, an insertion
or a suffix replacement, the new items go in on finish.

From `proofs/lean`, inspect the workers
selected for mandatory and disposable elements.

```sh
lake env lean --run tools/CoreLibrary.lean -- --client ../../core/bench/vector-splice/owners.vive splice_case
lake env lean --run tools/CoreLibrary.lean -- --client ../../core/bench/vector-splice/auto_close.vive auto_close
```

## Decide whether to remove the tail

Use [`vector_pop_if`](vector_pop_if.vive) to take the last resident.
Empty input returns the vector on refusal. Success yields a mandatory
decision holding the prefix, followed by the original tail.

- Call `vector_pop_if_keep` with the decision and the edited tail or a
  replacement. The vacant slot is large enough to hold either.
- Call `vector_pop_if_remove` with the decision to recover the prefix.
  The caller still owns the removed resident and can reuse the vector
  before settling that resident.

The [checked Core contracts](../Vive/Core/Reference/Library/VectorPop.lean)
cover these transfers and unchanged memory and capacity. From `proofs/lean`,
inspect all three workers in the [mandatory tail client](../bench/vector-pop-if/held.vive).

```sh
lake env lean --run tools/CoreLibrary.lean -- --client ../../core/bench/vector-pop-if/held.vive held_trace
```

## Compare adjacent residents

For structural equality, call [`dedup(edit vec)`](dedup.vive) from
`std.vector`. The [record example and execution proof](../bench/vector-dedup/README.md#execution-in-core)
show how Vive selects equality for the resident type.
An owner key is its sequence of words. Even if two adjacent keys occupy
different allocations, the first resident of the run stays in the vector.
The later duplicates are released in input order. Capacity stays the
same. Two equal keys separated by a different key both survive.
The [owner model](../Vive/Core/Reference/Library/VectorDedup/Owners/Model.lean)
accounts for the identities of both the retained and released residents.
The [`collapsed` caller](../tests/integration/tooling/vector.vive) wraps
completion in `Some(0)`. Its proof checks the selected compaction,
the instruction bound and the returned tag. For this owner case the
bound counts original residents and their payload words.
From `proofs/lean`, inspect the selected Core instructions, including the
equality worker, for the [owner client](../bench/vector-dedup/dedup_owners.vive).

```sh
lake env lean --run tools/CoreLibrary.lean -- --client ../../core/bench/vector-dedup/dedup_owners.vive dedup_owners_run
```

Open a [comparison scan](vector_dedup_by.vive) with
`vector_dedup_by(move vec)`. Empty input returns the vector on refusal.
`vector_dedup_pair` transfers a decision handle, the later resident and
the earlier resident, in that order. At exhaustion it returns the intact
scan. `vector_dedup_same` takes the updated earlier resident and leaves
the later duplicate with the caller. `vector_dedup_distinct` takes both,
commits the earlier resident and holds the later one for the next comparison.

`vector_dedup_finish` returns the committed prefix, the pending earlier
resident and the unread suffix in order. These five operations preserve
capacity and release no resident. The [checked Core contracts](../Vive/Core/Reference/Library/VectorDedup/Model.lean)
describe the individual transfers. They make no assumption about how the
caller compares, edits or settles the residents.

From `proofs/lean`, inspect the selected bodies for a
[mandatory duplicate](../bench/vector-dedup-by/held.vive).

```sh
lake env lean --run tools/CoreLibrary.lean -- --client ../../core/bench/vector-dedup-by/held.vive held_trace
```

## Storage, costs and evidence

`Vector<T>` is an alias for `buffer<T>`. A signature that shows `buffer<T>` accepts a vector without conversion. The [storage workers](vector_storage.vive) choose growth from zero to four and double capacity for successive pushes, subject to checked arithmetic. Records sit inline. Relocating the buffer transfers their owned descriptors and preserves the payload allocations. Push takes amortized O(1) element transfers. Pop, exchange, swap and swap removal take O(1).

`v.reserve(edit xs, extra)` first computes the required total
`xs.len + extra`. Overflow refuses before allocation. If the total
fits the existing capacity, no request is made. Otherwise the worker
asks for the larger of the total and the next geometric capacity.
If doubling overflows, it still tries the required total.
`v.reserve_exact` uses only that total when growth is needed.

Ordered insertion validates the index before requesting growth. It carries the incoming item forward through the suffix with `buffer.exchange` and puts the last displaced item into spare space. Ordered removal opens a `compact<T>` at the index, transfers the requested item out and calls `compact_finish` to move unread owners forward into the gap. Both edits take O(n) worst-case time. A contiguous compaction cursor closes immediately. The current native emitter lowers these library loops. The [indexed edit study](../bench/vector-shifts/README.md) identifies the compiler used for its historical timings. [Compaction source](compaction.vive) · [Compaction checks](../bench/vector-compact/README.md)

`buffer.exchange` and `buffer.swap` preserve length and capacity and perform no allocation or disposal. An exchanged owner carries its issuing bank and epoch with its storage. When observation is enabled, dropping the owner records its original receipt. [Observed exchange](../tests/integration/linked_calls/exchange-owner.vive)

`buffer.copy_within vec first stop dest` copies the original half-open interval into the same exclusive buffer. Both extents must fit even for empty or identical ranges. Refusal preserves the buffer. Overlapping native copies preserve representation bits, including floating-point payloads. Reference charges one instruction. [Indexed resource traces](../bench/algorithms/indexed.vive) · [Copy fixtures](../bench/slice-range-transforms/README.md)

Core checks generic bodies with abstract element types and follows both exits. It rejects uses of moved slots, aliased ownership transfers, nominal type mismatches and abandoned owned locals. Records with identical fields have distinct nominal types. `pack` moves fields in and `unpack` moves them out. Recursive records can own children through buffers, sparse slots or compaction storage, including through generic wrappers. Inline layouts must be finite, and type arguments must reach a finite set of specializations. Native output contains reachable concrete procedures. Recursive disposal uses existing storage with stack usage independent of descendant count. [Recursive clients](../bench/owned-vector/recursive.vive) · [Typed references](../bench/read-ref/README.md) · [Other owning collections](owned-collections.md)

The [storage model](../Vive/OwnedStorage.lean) proves conservation for modeled push, pop and disposal. The [array model](../Vive/Core/IndexedBuffer.lean) covers indexed moves. [Compiler and native checks](../bench/owned-vector/check.py) exercise invalid programs, refused growth, payload addresses and exactly-once destruction through the implementation. Refinement from the full compiler to these models remains open.
