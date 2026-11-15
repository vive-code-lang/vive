# A two-row typed collection

This example combines the owned table with typed fields. Run its native witness before moving to the [scan interface](../bootstrap_typed_scan/README.md) or [live client](../bootstrap_typed_client/README.md). `TypedCollection` owns two optional `TypedDocument` rows. Insert accepts a vacant handle. Update and delete require an occupied one. A row lookup borrows the selected document so callers can use the existing field projections. The handles 0 and 1 belong to this collection.

`document_copy` retains the field capacity and visits occupied slots. It copies each `Field` into a fresh document, preserving absent fields, explicit null, signed integer bits, booleans and UTF-8 text. The caller supplies mutable scratch large enough for the longest text field. One buffer serves all fields. A refusal may change the scratch contents. Insert and update publish a document only after every field has been copied. [Document copy](../bootstrap_typed_fields/document.vive) · [Collection](collection.vive)

The witness clears and drops every caller-owned document after its write, then overwrites the input and scratch buffers before reading stored fields. A short-scratch update refuses after copying earlier scalar fields. The caller can still read the previous row and its sibling. A successful update changes the signed integer, null position and text. Delete makes the handle available for a new row containing an empty string. [Checked witness](witness.vive) · [Native example](example.c)

Run the example with the checked Core compiler from the Vive repository root.

```sh
cd core
lake build nativeC
out=$(mktemp -d)
src=../ports/defradb/bootstrap_typed_collection
.lake/build/bin/nativeC export "$src/witness.vive" inspect vive_typed_collection > "$out/collection.c"
cc -std=c11 -O2 -Iruntime "$out/collection.c" "$src/example.c" -o "$out/collection"
"$out/collection"
```

Retained deletion marks an owned slot without releasing its fields. Active lookups and scans skip it. Inclusive scans visit occupied slots in handle order and can report the deleted status separately from an absent field. Staged copies deep-copy every occupied row and preserve those status bits. Physical delete continues to release a live slot. [Typed client operations](../bootstrap_typed_client/README.md)
