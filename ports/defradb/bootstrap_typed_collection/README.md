# A two-row typed collection

`TypedCollection` stores a `TypedDocument` at each occupied local handle, 0 or 1. Lookup lends the document to its caller for field projection. Insert and update copy the supplied document, so the caller can reuse the source immediately. [Collection operations](collection.vive) · [Document copy](../bootstrap_typed_fields/document.vive)

| Operation | Required state | Result |
| --- | --- | --- |
| Insert | Vacant | Publish a copy after every field succeeds. |
| Update | Live | Replace the row once its copy is complete. |
| Delete | Live | Drop all fields and free the handle for reuse. |
| Retire | Live | Keep the handle occupied and its fields readable through an inclusive scan. |

A copy preserves field capacity, empty slots, explicit nulls, signed integer bits, Booleans and UTF-8 text. Provide a mutable scratch buffer as large as the longest text field. One buffer serves all fields. A failed copy may overwrite scratch and leaves the resident rows intact. A staged collection copy preserves the retired flag as well as the fields. [Field ownership](../bootstrap_typed_fields/README.md)

## Run the ownership and refusal example

From the Vive root, use the [Core toolchain](../../../core/README.md) and a C compiler. The witness clears its caller-owned documents and overwrites both buffers after writing. It tries an update that runs out of scratch after copying earlier fields, reads both original rows, then updates, deletes and reuses the handle with an empty string. [Witness](witness.vive) · [C caller](example.c)

```sh
(cd core && lake build nativeC)
src=ports/defradb/bootstrap_typed_collection
out=$(mktemp -d)
VIVE_STDLIB="$PWD/core/std" core/.lake/build/bin/nativeC export "$src/witness.vive" inspect vive_typed_collection > "$out/witness.c"
cc -std=c11 -O2 -Icore/runtime "$out/witness.c" "$src/example.c" -o "$out/example"
"$out/example"
```

Success prints `independent typed rows, refused clone, update, delete and reuse`. Continue with the [scan API](../bootstrap_typed_scan/README.md) for borrowed reads or the [typed client](../bootstrap_typed_client/README.md#inspect-retained-rows) for retirement through the wire protocol.
