# Typed views of existing storage

Use `ref<T>` for one initialized object and `slice<T>` for a sequence of them. Use `view<T>` or `mutview<T>` when the caller owns bytes and you want to access them with [T’s native layout](../objects/README.md#native-objects). Opening a view borrows the region in place. The following helper returns a mutable view whose lifetime is tied to `data`. [Source](access.vive)

```vive
proc project<T> in data:mutbytes first:word count:word out?:mutview<T>@data ok = out err =
  view.open out data first count ?
  return ok
end
```

`first` is a **byte offset** and `count` is an **element count**. The region must fit. If it is nonempty, the address `base + first` must satisfy the alignment of `T`. The mutable view requires exclusive access. While it is live, the parent cannot read or write the borrowed bytes.

You can read fields of a record in a view and assign them in a mutable
view, as in `rows[index].row.on = rows[1].row.on`. The assignment evaluates the
index once, evaluates the right-hand side, then reads the whole element,
replaces the field and writes the element back. This preserves any sibling
fields changed by the right-hand side. An invalid index or malformed field
prevents the final write. Earlier effects of the right-hand side remain.

Inline arrays support the same field syntax. For example,
`batch.entries[i].row.on = batch.entries[j].row.on` copies the selected
element, updates it and exchanges it with the resident. Core checks the
element's copy and forget permissions. To update several fields together,
read one element into a local, edit it and assign it back.
`batch.entries[i] = item` leaves a copyable `item` available.
`batch.entries[i] = move item` transfers it.

## Inspect one replacement

From the repository root, run `./dev build vive` with the [Core toolchain](../../../README.md#try-it). Then inspect the bytes after `replace` writes a `Sample`.

<!-- vive:run -->
```sh
core/.lake/build/bin/vive opt inspect core/tests/integration/object_views/access.vive replace \
  --emit reference -- hex:00ab01000200feff 0 1 -3
```

```json
{"status":"ok","result":-2,"mutableBytes":[[1,171,253,255,253,255,253,255]]}
```

At offset zero, the view covers one eight-byte row. `replace` reads the previous row, fills the three integer fields with −3 and sets its boolean. The JSON result is `-2`, the previous row’s last history value. `mutableBytes` contains the updated region, shown below in hexadecimal.

| Field | Before | After |
| --- | --- | --- |
| `on` | `00` | `01` |
| Padding | `ab` | `ab` |
| `measurement` | `01 00` | `fd ff` |
| `history` | `02 00 fe ff` | `fd ff fd ff` |

## Read and write a view

| Instruction | What it checks or changes |
| --- | --- |
| `view.len` | Reports the element count. |
| `view.read dst region index ?` | Checks the index and every restricted integer and boolean in the selected object before publishing a value. |
| `view.write region index src ?` | Checks the index, copies the initialized member bytes and preserves padding. The source remains live. |
| `array.fill dst value` | Initializes each element of an array with a copy of `value`. |

Indexed reads and writes lower to the view operations. C callers pass a typed pointer and an element count. Rust value-root bindings take a slice or mutable slice. The entry checks the full storage extent including padding. The caller supplies live storage and respects mutability. Native accesses copy member bytes through temporaries, using native byte order. Reference models aligned region bases and little-endian storage. For a wire format with a specified byte order or unaligned fields, use packed-byte layout operations.

With Clang installed, run the [native comparison](check.py) from the root.

```sh
./dev build vive nativeC
python3 core/tests/integration/object_views/check.py
```

The runner compares the full byte image to Reference on success and refusal, including malformed fields and the padding sentinel. It tests address alignment separately by starting one byte into aligned storage and opening a view seven bytes later. It also checks that the compiler rejects a parent read while the mutable child is live.
