# Typed views of existing storage

Use `slice<T>` or `ref<T>` to borrow existing typed objects. Use `view<T>` or `mutview<T>` to interpret aligned storage without assuming that the underlying allocation has C type `T`. Both use the [native object layout](../objects/README.md). No copy of the region or heap allocation is needed.

```vive
fn increment(data:mutbytes, start:word, count:word, index:word) -> result:i32
  let elements:mutview<i32>
  view.open elements data start count ?
  next = elements[index] + 1
  elements[index] = next
  return next
```

`view.open` takes a **byte offset** and an **element count**. The entire region must fit. For a nonempty region, the resulting address must satisfy the element alignment. The mutable form requires exclusive access to `mutbytes`. While the child is live, a parent read or write conflicts with that mutable loan. Helpers can declare a returned view rooted in the incoming descriptor, as [project](access.vive) does.

`view.len` reports the count. `view.read dst region index ?` checks the index and every restricted integer or boolean in the selected object before publishing a value. `view.write region index src ?` checks the index and writes initialized member bytes, preserving padding. It does not consume the source. `array.fill dst value` initializes each element from a copy of the supplied value. The ordinary index forms lower to these operations.

A C view parameter accepts a typed pointer and an element count. A generated Rust value-root binding accepts a slice or mutable slice. The ordinary host range checks apply to the entire storage extent, including padding. A trusted C caller supplies live storage and obeys the declared mutability. Reads and writes use byte copies without dereferencing a reinterpreted typed pointer. Native byte order applies. The reference machine models little-endian storage and aligned region bases. Use the existing packed-byte layout operations for a specified wire byte order or an unaligned field.

Run `python3 tests/integration/object_views/check.py` from `core/` after building `vive` and `nativeC`. The checks compare the complete byte image with Reference, including a padding sentinel, malformed fields and refusal. The native cases also vary the real address independently of the offset.
