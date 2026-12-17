# Inline arrays, object layout and stable addresses

The [packet fixture](packets.vive) stores three samples inline, exposes the packet to C and lends one sample to a reader. A caller can move the same packet into a box when it needs a stable address.

```vive
pub type Samples = array<i16,3>
pub record Packet repr C align 32 tag:range<0,5> values:Samples serial:u32 derive copy forget

pub fn sample(p:ref<Packet>, index:word) -> value:i16 => p.values[index]
```

## Follow a packet through a box

From the repository root, run `./dev build vive nativeC` with the [Core toolchain](../../../README.md#try-it) and Clang. Then run the round trip.

<!-- vive:run -->
```sh
core/.lake/build/bin/vive run core/tests/integration/objects/packets.vive roundtrip -13
```

```json
{"status":"ok","result":-13}
```

`roundtrip` constructs a packet whose first sample is −13. It boxes the packet, then moves the descriptor into a `using` binding. `box_ref(&moved)?` lends the resident, and `read_first(&view.values)?` copies the first sample before the scope drops the box. Run `./dev check source --match objects/execution.py` from the root. The [execution client](execution.py) replays the packet and storage calls in Reference and compiles an independent [C caller](client.c) that declares the packet with an ordinary C array and checks size, alignment and offsets against the generated header.

In [`selected_write` and `selected_shift`](storage.vive), starting at zero advances the index to one before the caller computes the value two. The first worker writes the second element directly. The other uses a [carried exchange](../../../design/loop-optimizer.md#which-schedules-share-an-implementation) over that one element. Reference and the C client both read two after the call. Starting at one instead selects a missing element and refuses.

Use `./dev check source --test core/tests/integration/objects/check.py` for the [complete suite](check.py), including [layout diagnostics](admission.py) and [proof coverage](proofs.py). Only the proof client needs `viveCoverage`.

## Edit a boxed store

In [`edit_child`](storage.vive), `using on fail child` covers the slot
table until `cell.new(box, child)?` moves it into a cell. The `Open`
case takes the cell, and `using holder` releases it on exit. Inside
`with edit`, `store[0][0]` selects the first slot of that table. The
handler writes a new value before deciding whether to accept it.

<!-- vive:run -->
```sh
core/.lake/build/bin/vive run core/tests/integration/objects/storage.vive edit_child 0 0
```

The result is zero. The handler refused after writing zero, and the edit
survived. Change the first argument to `1`. The caller checks `index == 0`
before selecting the boxed item. The handler never runs and the value stays at 7.

## Measure storage without creating it

[`packet_page`](packets.vive) returns the size and alignment of an
opaque page containing an aligned packet array and a sparse store.
The [C caller](client.c) compares both results with its own struct.

```vive
pub opaque record Page<T> left:u8 values:T live:slots<Packet>

fn page_geometry<T>() -> size alignment:word
  return sizeof<Page<T>>(), alignof<Page<T>>()
```

For `T = array<Packet,2>`, the page occupies 128 bytes and needs
32-byte alignment. The size includes the padding before the array and
the descriptor for `live`. Allocated packet storage and occupancy bytes
belong to the store's backing allocation.

For a table of byte ranges, `sizeof<bytes>()` gives the spacing of
the descriptors and `sizeof<slice<bytes>>()` measures the single
descriptor for the table. Both occupy 16 bytes on the 64-bit target.
[`descriptor_geometry`](packets.vive) also checks the alignment of a
`mutview<Packet>` descriptor and the size of a `ref<Packet>` pointer.
Both use 8-byte alignment even when the packet requires 32-byte alignment.

For a type with a native object representation, `all_bits_valid<T>()` returns
1 when every bit pattern in each scalar field decodes. It follows nested
records and arrays at specialization time. Padding is allowed because
typed reads and writes operate on the fields. A boolean or a bounded
integer makes the result 0. In the example, the tagged word admits all
patterns, and the packet's tag must be in range. [Source](packets.vive)

## Access an array element

`T[N]` holds exactly `N` initialized elements. The length is fixed when the type is checked. `pack` consumes the elements in index order and `unpack` returns them. Copying, forgetting, disposal and transfer between workers follow the element type.

| Task | Operation |
| --- | --- |
| Read a copy | `items[index]` works on arrays, slices and buffers. |
| Replace a resident | Assign through an exclusive array or buffer when the old value can be forgotten. |
| Edit one element in a handler | `edit.call stamp pair.rows row index sample ?` borrows the element at `row`. An invalid row refuses before the call. Edits survive ordinary refusal, and only success publishes `sample`. The element must support copying and forgetting. |
| Borrow one element | `&items[index]` lends the original element of an array, slice or buffer. The [packet lookup](packets.vive) passes `&packets[row]` directly to `sample`. |
| Lend a range | `view := items[start,count]` borrows contiguous elements. The generic `read_first` selects `items[0,3]` and returns `view[0]`. |
| Recover the old value | `array.exchange array index item ?` swaps the resident with `item`. Bounds refusal preserves both sides. |

In a Surface [editor call](storage.vive), write the handler, container
and index first. `..` fills one run of the remaining places by name.
For example, `edit.call replace_at holder 0 .. previous ?` edits the
buffer in cell 0. It passes the caller's `index` and `value` and names
the handler's `old` result `previous`. A logical `fn` can infer a fresh
result's type from the resident, even when the handler is generic.

Use an ordinary function call to edit one item per store.
In `write_at`, `insert` receives the owned buffer and the counter in a
single slot. A vacant slot refuses before `insert` runs. Once it runs,
both changes survive ordinary refusal and only success publishes the count.

In [`images`](packets.vive), `if try slots.has(b, index)` skips a missing
second slot. Otherwise `pair` edits one field of each resident. To
lend two fields of the same image, use
`pair(edit a[0].left, edit a[0].right, 1)?`.

[`exchange_image`](packets.vive) swaps the two owned buffers in
`books[0][i]`, then swaps their first elements. If the image is missing,
`on fail` returns the original first element. Neither owner moves.
The reference and native clients check both outcomes.
[`sourceFramed`](proofs.py) covers both the two-store call and the nested selection.

## Native objects

Choose the parameter mode when a procedure changes a record or array.
In [`mark`](packets.vive), `edit p:Packet` writes to the caller's packet.
With `val p:Packet`, the procedure would update a private copy. If you
omit the mode, the native exporter rejects writes that the caller could
lose. Rebuild object-only dependencies to include inline array writes
in their published effect summaries.

An explicit move exchanges the saved-word stacks of two slots even
when the C worker builds the value in its final storage. In
[`saved_result`](../linked_calls/saved-result.vive), moving `staged`
puts its empty stack in the result and the caller’s `restore` refuses.
Direct construction keeps the caller’s saved 73. Division by zero
refuses before either transfer and leaves that word available.

`repr C` exposes a public product in declaration order. Fields may contain integers, booleans, IEEE bit carriers, inline arrays and other C products. The object profile uses naturally aligned integer widths. `align N` requests a minimum power-of-two alignment and also works on internal records. The C compiler checks size, alignment and each field offset. Internal calls and temporaries may use a different representation.

A generic parameter used as a C field, typed view element or C callback argument acquires the `cObject` requirement. Declaration tools report the requirement and callers must satisfy it after substitution. A phantom parameter that contributes no field remains unconstrained. [Generic fixture](generic.vive)

`nativeC export-many` emits a header with `vv_obj_Packet`, `field_tag` and `field_values.data`. The array wrapper contains one C array, so the wrapper can be copied or returned by value. A `ref<T>` takes a pointer to one initialized object. A `slice<T>` takes the first pointer and an element count. The entry checks alignment, extent, required disjointness and restricted integer values. The caller keeps the objects initialized and live through the call. The status ABI writes fresh results only on success. Rust value roots can generate `repr(C)` structures with explicit alignment. For byte-backed input, see [typed views](../object_views/README.md).

For repeated fields containing the same one- or two-byte integer range,
the C entry can check several values in one word. In [`copy_bands`](packets.vive),
both arrays must contain values from −80 to 80. The [C caller](client.c)
puts 81 at the end of the second array. Admission refuses the call before
the first array or the result changes. Replacing 81 with 80 allows the copy.

The [execution client](execution.py) also generates C for a record nested
32,768 levels deep. The exporter keeps field paths on a work stack.
Compiling a caller that instantiates such a deeply nested type can require
a larger stack in the C compiler. The C caller tests a separate sequence
of 256 nested single-element arrays. Validation of the typed argument
and the read from a view both check element zero directly at each layer.
Either can refuse without overwriting the result.

## Allocation

A buffer maintains an initialized prefix. `slots<T>` tracks occupancy at each position. Explicitly aligned residents use the runtime’s `VV_REALLOC` and `VV_FREE` hooks by default. A product can [select a C allocator](../allocators/README.md). Both paths preserve alignment through resizing, and refusal preserves the original allocation and residents. Rust-owned objects use allocation and release callbacks with the original size and alignment.

The [box library](../../../std/box.vive) wraps one initialized `cell<T>`. `box_new` takes a disposable value on success and returns it on allocation refusal. Moving the descriptor preserves the cell’s address. `box_ref` lends access rooted in the box, and a live loan prevents consumption. `box_take` consumes the box, releases the backing and returns the value. The address stays valid until consumption or disposal.

An internal two-case variant can represent the empty case with a null pointer when the other case contains a guaranteed live cell. During recursive destruction, dead cell descriptors link back to the suspended parent. Even a deep chain can be destroyed with bounded stack space and no allocation. If alignment cannot encode all the return sites in a cycle, the descriptor reserves a second word. Public C objects keep their declared layout. [Recursive storage fixture](storage.vive)
