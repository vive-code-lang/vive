# Two owned collections

A `Registry` holds two independently created tables. Word selectors 0 and 1 identify collection slots within this registry. Document handles 0 and 1 are local to each table. An occupied collection selector refuses a second creation and keeps its existing table. An insert moves the selected table out of its slot, calls the existing table operation and returns the table to its original slot on either outcome. A get borrows only the selected table. [Registry](collections.vive) · [Existing table](../bootstrap_owned_table/table.vive)

The witness inserts different documents at handle 0 of both collections and another document at handle 1 of the first collection. It mutates and drops the input, attempts duplicate creation for both live collections, then reads the same registry. Seven comparisons check four document fields, the first collection's extra row, its absence from the second collection, and an unavailable selector. The result is 127. For example, reading field 0 of handle 0 returns 11 in collection 0 and 29 in collection 1. [Witness](witness.vive)

Run from the Vive repository root.

```sh
cd core
lake build nativeC
out=$(mktemp -d)
src=../ports/defradb/bootstrap_collections/witness.vive
.lake/build/bin/nativeC reference "$src"
.lake/build/bin/nativeC "$src" > "$out/collections.c"
cc -O2 -std=c11 -Iruntime "$out/collections.c" -o "$out/collections"
test "$("$out/collections")" = 127
```

These bounded word selectors carry no Defra collection identity. The witness uses the existing unsigned-word document format.
