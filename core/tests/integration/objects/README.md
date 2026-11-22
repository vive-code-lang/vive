# Inline arrays, object layout and stable addresses

`array<T,N>` holds exactly `N` initialized elements inline. The count is a positive decimal constant. `pack` consumes its elements in index order and `unpack` returns them. Copy, forget, disposal and transfer between workers follow the element type. A shared reference or slice still points at the original storage.

```vive
type Samples = array<i16,3>
record Packet repr C align 32 tag:range<0,5> values:Samples serial:u32 derive copy forget

fn sample(p:ref<Packet>, index:word) -> value:i16 = p.values[index]
```

A typed index reads a copy of a resident. For an exclusive array or buffer, assignment replaces the resident if the old value can be forgotten. Use `array.get ref array index ?` to borrow, `slice.open slice array start count ?` to lend a range, or `array.exchange array index item ?` to retain the previous value in `item`. Bounds refusal preserves both sides. The same read syntax works on slices and buffers.

## Native objects

`repr C` exposes an ordinary public product in field order. Fields can be integers, booleans, IEEE bit carriers, inline arrays and other C products. `align N` requests a minimum power-of-two alignment. Alignment is also available on internal records. The C compiler checks the object size, alignment and each field offset. This object profile uses naturally aligned integer widths. The declaration does not force internal temporaries or calls to use an aggregate in memory.

A generic parameter used as a C field, typed view element or C callback argument acquires the `cObject` requirement. Declaration tools report it and callers must satisfy it after substitution. A phantom parameter that contributes no field remains unconstrained. See [generic.vive](generic.vive).

`nativeC export-many` emits headers with `vv_obj_Packet` and members such as `field_tag` and `field_values.data`. The array wrapper is a single C array, so it can also be copied and returned as a value. An incoming `ref<T>` takes a pointer to an initialized C object. A `slice<T>` takes the first pointer and an element count. The entry checks alignment, extents, required disjointness and restricted integer values. The caller supplies live initialized objects for the duration of the call. The status ABI writes fresh results only on success. Value roots can generate Rust `repr(C)` structures and bindings including explicit alignment.

## Allocation

Buffers maintain an initialized prefix and `slots<T>` tracks sparse occupancy. By default, explicitly aligned types use the runtime’s `VV_REALLOC` and `VV_FREE` hooks. A product can [select a C allocator](../allocators/README.md). Both paths preserve alignment through reallocation. A refused resize preserves the original allocation and residents. The Rust-owned object path uses its own allocation and release callbacks with the original size and alignment.

Import [box.vive](../../../std/box.vive) for a private, one-cell owner backed by an initialized `cell<T>`. `box_new` consumes a disposable value on success and returns it on allocation refusal. Moving the resulting descriptor leaves the cell at the same address. `box_ref` lends shared access rooted in the box. `box_take` consumes the box, returns the value and releases the backing. A live loan prevents consumption. Stability lasts until consumption or disposal and does not extend the lifetime of a loan.

An internal two-case variant can use the null representation of a guaranteed cell field for an empty case. Stored cells always point to a live value. During recursive destruction, dead cell descriptors link back to the suspended parent, so even a deep chain needs no allocation or growing call stack. A cycle with more return sites than alignment can encode reserves a second word. Public C objects keep their declared layout.

From `core/`, run `lake build vive nativeC` and `python3 tests/integration/objects/check.py`. The [C caller](client.c) independently declares the packet with an ordinary C array and compares the complete geometry. The [Vive fixture](packets.vive) exercises generic array borrowing, sparse growth and retrieval after a box move.
