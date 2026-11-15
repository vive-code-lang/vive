# Typed bootstrap document fields

This component defines the stored field values used by the typed collection. Start with its native witness, then continue to [typed input](../bootstrap_typed_input/README.md) for decoding and [queries](../bootstrap_typed_scan/README.md) for reads. `TypedDocument` has a caller-selected number of field slots. An occupied slot owns a `Field` variant. Scalar alternatives store their own word and the text alternative owns its `PackedBytes` directly. Readers borrow the active payload. Its constructors accept a signed 64-bit integer carried as a two's-complement word, a boolean with value 0 or 1, UTF-8 text, or explicit null. The corresponding projections refuse a different kind. An empty slot has no value. Clearing an occupied slot destroys its field. [Field operations](fields.vive) · [Document operations](document.vive)

The text constructor checks the caller's byte limit and validates complete UTF-8 scalars before copying into the standard library's privately owned `PackedBytes`. `field_copy` uses a caller-provided byte scratch area for text because the packed representation exposes a checked writer and constructor. A successful clone owns its storage. The scratch area must fit the text and can be overwritten. A refused copy leaves its source readable. Scalars require no text scratch. [UTF-8 validation](utf8.vive)

The executable witness stores two documents. It copies a text field to the second document, clears the original field, overwrites both input and scratch, and then reads the two documents. The C example supplies only byte buffers and scalar observations. Its cases distinguish text `7` from integer 7, false from integer zero, null from absence and empty text, and check every octet of `é中🙂`. [Two-document witness](witness.vive) · [Executable caller](example.c)

From the Vive repository root, run the Core export and native example.

```sh
cd core
lake build nativeC
out=$(mktemp -d)
src=../ports/defradb/bootstrap_typed_fields
.lake/build/bin/nativeC export "$src/witness.vive" inspect vive_typed_inspect > "$out/fields.c"
cc -std=c11 -O2 -Iruntime "$out/fields.c" "$src/example.c" -o "$out/fields"
"$out/fields"
```

The representation is in-process. The constructor tags are private to this library. The example uses local field positions and does not define a command format or a mapping from external schema kinds.
