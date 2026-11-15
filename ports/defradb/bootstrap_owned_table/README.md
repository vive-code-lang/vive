# A two-document table in checked Core

Start here for the smallest owned document-table example. It demonstrates local ownership and persistence operations without a DefraDB query server. The table owns two document slots addressed by local handles 0 and 1. Each document owns a sequence of unsigned word fields. `table_insert` copies all fields from its caller's input. `table_get` borrows the selected record and returns a single field by position. An occupied slot, an unavailable handle, an absent field or allocation refusal takes the ordinary error exit.

The witness uses one mutable input for both inserts. It overwrites the input to prepare the second document, overwrites it again after both inserts, then drops it. Four reads on the same live table recover the two distinct field pairs. The result is a four-bit mask in handle and field order. All four comparisons set the mask to 15.

From the Vive repository root, compile and run the witness.

```sh
cd core
lake build nativeC
out=$(mktemp -d)
src=../ports/defradb/bootstrap_owned_table/witness.vive
.lake/build/bin/nativeC reference "$src"
.lake/build/bin/nativeC "$src" > "$out/table.c"
cc -O2 -std=c11 -Iruntime "$out/table.c" -o "$out/table"
test "$("$out/table")" = 15
```

For a distinct observable value, run `.lake/build/bin/nativeC reference "$src" observe 11 13 29 31 1 0`. It returns 29. Moving the first insert below the first two overwrites in `populated` makes the four-field run return 12. Both fields of the second row still match. [Table](table.vive) · [Witness](witness.vive)

The formal plan's compiler at `0009ef0cde2ac11d1a592d683b34b492edc88784` also admits the fixed-width variant. Its checked word-frame `copy` transfers two words from each input into a separate region of a four-word backing allocation. With that compiler, run `nativeC reference /path/to/plan-frame.vive` and read the final word in the reported frame. [Plan-frame witness](plan-frame.vive)

This scope covers one in-process collection, two assigned handles and word-valued fields. The formal bootstrap value grammar, full create/update/delete/list interface and database acceptance tests are separate milestones.

## Point update, delete and reuse

`table_update` checks that the handle is occupied, copies the replacement input into a new document, and only then takes the resident document. A refused copy leaves the resident untouched. A successful replacement occupies the same slot, and the sibling document remains readable. `table_delete` takes and drops one resident. Updating or deleting an absent handle returns the ordinary error exit. A later insert may reuse the freed handle. [Point operations](table.vive)

The point witness performs one complete history on one table. Its default inputs use handles 0 and 1. It captures the updated row's first field, deletes the row, checks four refused operations on vacant or out-of-range handles, inserts a replacement in the vacant slot, and reads the sibling and the reused slot before returning the captured value 71. The `point` entry can also read one selected handle and field at each stage. These are local handles and unsigned word values. [Point witness](point.vive)

```sh
cd core
src=../ports/defradb/bootstrap_owned_table/point.vive
.lake/build/bin/nativeC reference "$src"
.lake/build/bin/nativeC reference "$src" point 0 0 1 1 11 29 71 73 89
out=$(mktemp -d)
.lake/build/bin/nativeC "$src" > "$out/point.c"
cc -std=c11 -O2 -Iruntime "$out/point.c" -o "$out/point"
"$out/point"
```
