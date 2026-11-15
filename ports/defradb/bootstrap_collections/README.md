# Two owned collections

Use this example to compose two owned collection tables. For an interactive interface, continue to the [terminal client](command_client/README.md); for typed fields, continue to the [typed collection](../bootstrap_typed_collection/README.md). A `Registry` holds two independently created tables. Word selectors 0 and 1 identify collection slots within this registry. Document handles 0 and 1 are local to each table. An occupied collection selector refuses a second creation and keeps its existing table. An insert moves the selected table out of its slot, calls the existing table operation and returns the table to its original slot on either outcome. A get borrows only the selected table. [Registry](collections.vive) · [Existing table](../bootstrap_owned_table/table.vive)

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

The collection API also supports point update and delete. Both operations return the selected table to its registry even when the row operation refuses. A vacant row can be inserted again under the same local handle. In `crud.vive`, two collections start with different values at handle zero. Updating the left row preserves the right row, then deleting and reusing the right handle preserves the updated left row. The five field reads are 11, 41, 29, 41 and 83. A read, an update and a repeated delete of the vacant right row all refuse before reuse. [CRUD history](crud.vive)

Use the compile and link commands above with `crud.vive` as the source. Its standalone result is 31. To inspect one actual observation, run `nativeC reference /path/to/crud.vive history 11 29 41 83 2`. Observation 2 returns the sibling's field, 29.

## Ordered read

`collection_next` borrows the selected collection and returns its first matching live row at or after `start`, in ascending local handle order. The caller can start the next read at the returned handle plus one. Zero disables filtering. A nonzero filter flag requires the word at `filter_field` to equal `expected`. A missing predicate field does not match.

The three outputs are the handle, selected-field presence, and selected word. An occupied row with a missing selected field returns its handle, presence zero, and zero in the value output. A stored zero has presence one. An absent collection or exhausted scan takes the ordinary error exit. The table derives the scan bound from the borrowed slot storage. [Collection read](collections.vive) · [Table scan](../bootstrap_owned_table/table.vive)

The standalone witness captures the equality match 29 on a live registry, deletes its lower neighbor and checks that a subsequent unfiltered read reaches handle one. The `scan_probe` procedure also walks successive matches on one borrowed registry across update, delete and reuse histories. [Ordered witness](scan.vive)

```sh
cd core
src=../ports/defradb/bootstrap_collections/scan.vive
.lake/build/bin/nativeC reference "$src"
.lake/build/bin/nativeC reference "$src" observe 2 0 0 1 0 1 0 0 11 29 71 83 2
```
