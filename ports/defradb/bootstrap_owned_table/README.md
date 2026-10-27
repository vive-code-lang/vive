# A two-document table in checked Core

The table owns two document slots addressed by local handles 0 and 1. Each document owns a sequence of unsigned word fields. `table_insert` copies all fields from its caller's input. `table_get` borrows the selected record and returns a single field by position. An occupied slot, an unavailable handle, an absent field or allocation refusal takes the ordinary error exit.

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
