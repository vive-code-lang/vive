# A two-document table in checked Core

A `Table` holds up to two documents at local handles 0 and 1. Each document owns a sequence of unsigned words. `table_insert` copies that sequence, and `table_get` borrows a row and returns the word at a field position. The table lives in memory for the lifetime of its owner. For a registry with multiple collections, continue to [two owned collections](../bootstrap_collections/README.md). [Table implementation](table.vive)

## Check that inserts survive input reuse

The witness fills both slots from one mutable input, overwriting it between writes and dropping it before reading either row. It compares all four stored fields with the original values. Each match sets one bit in handle and field order, so four matches give 15. [Witness](witness.vive)

From the Vive root, use the [Core toolchain](../../../core/README.md) and a C compiler to compare reference execution with a native executable.

```sh
(cd core && lake build nativeC)
export VIVE_STDLIB="$PWD/core/std"
native=core/.lake/build/bin/nativeC
src=ports/defradb/bootstrap_owned_table
out=$(mktemp -d)
"$native" reference "$src/witness.vive"
"$native" "$src/witness.vive" > "$out/witness.c"
cc -std=c11 -O2 -Icore/runtime "$out/witness.c" -o "$out/witness"
"$out/witness"
```

The reference prints `{"status":"ok","result":15}` and the executable prints `15`. To inspect one field, run `"$native" reference "$src/witness.vive" observe 11 13 29 31 1 0` in the same shell. Handle 1, field 0 contains 29. If you move the first insert past the first two overwrites in `populated`, only the second row matches and the mask becomes 12.

## Point update, delete and reuse

Insert requires a vacant handle. Update and delete require an occupied one. Update copies the replacement before taking the resident document. If allocation fails, the original and its sibling remain readable. Delete drops one document and frees its handle for reuse. Unavailable handles and absent fields take the error exit.

The point witness updates one row, saves its first field, deletes the row, exercises four refusals and reinserts at the vacant handle. In the same shell, run both probes. [Point witness](point.vive)

```sh
"$native" reference "$src/point.vive"
"$native" reference "$src/point.vive" point 0 0 1 1 11 29 71 73 89
```

The default result is the saved word 71. The second invocation selects the updated row's second field, 73.

## Inspect a fixed-width copy

The frame witness copies two words per input into separate regions of one four-word allocation. Run `"$native" reference "$src/plan-frame.vive"` and read the last row’s `word`, which is 15. The earlier formal-plan experiment used compiler revision `0009ef0cde2ac11d1a592d683b34b492edc88784`. [Frame witness](plan-frame.vive)
