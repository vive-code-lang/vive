# Typed bootstrap document fields

A `TypedDocument` owns a fixed number of slots chosen by its caller. A slot can be empty or hold a `Field`. Clearing an occupied slot drops the value, including any text storage it owns. [Document operations](document.vive) · [Field operations](fields.vive)

| Stored value | Representation and read behavior |
| --- | --- |
| Absent | The slot has no field to borrow. |
| Null | The slot is occupied. `read_null` succeeds. |
| Integer | A word carries the two’s-complement bits of a signed 64-bit integer. |
| Boolean | A word carries 0 or 1. Its type distinguishes false from integer zero. |
| Text | Owned `PackedBytes` contain valid UTF-8, including the empty string. |

Projections borrow the payload and refuse a different kind. The text constructor checks the caller's byte limit and validates complete UTF-8 scalars before copying. `field_copy` writes text into caller-supplied scratch and constructs an independent owner. The scratch must fit the text and can be overwritten after the copy. On refusal the source remains readable. Scalar copies need no scratch. [UTF-8 validation](utf8.vive)

## Check that a copy owns its text

From the Vive repository root, use the [Core toolchain](../../../core/README.md) and a C compiler. The witness copies a field, clears the original and overwrites the input and scratch before reading the copy. The C caller checks text `7` versus integer 7, empty text versus null and absence, and each byte of `é中🙂`. [Witness](witness.vive) · [Caller](example.c)

```sh
(cd core && lake build nativeC)
src=ports/defradb/bootstrap_typed_fields
out=$(mktemp -d)
VIVE_STDLIB="$PWD/core/std" core/.lake/build/bin/nativeC export "$src/witness.vive" inspect vive_typed_inspect > "$out/witness.c"
cc -std=c11 -O2 -Icore/runtime "$out/witness.c" "$src/example.c" -o "$out/example"
"$out/example"
```

Success prints `integer 7, text 7, false, zero, null, absence, empty text and copied UTF-8`. For the external kind bytes, see the [field decoder](../bootstrap_typed_input/README.md). For queries that borrow these values, see [typed scans](../bootstrap_typed_scan/README.md).
