# Two owned collections

A `Registry` owns two independent [word tables](../bootstrap_owned_table/README.md). A collection selector and a row handle are each 0 or 1. The pair `(collection, handle)` identifies a row within this registry. Creating an occupied collection refuses and retains its table. Reads borrow the selected table. For writes the registry moves the table out, applies the operation, and returns it to its slot on success or refusal. [Registry operations](collections.vive)

Use the [terminal client](command_client/README.md) for interactive commands and reopening a journal. For Boolean, integer, null and text fields, use the [typed collection](../bootstrap_typed_collection/README.md).

## Check that collections are independent

From the Vive root, use the [Core toolchain](../../../core/README.md) and a C compiler. The witness writes to handle 0 in both collections and to handle 1 in the first. It overwrites and drops the input and attempts duplicate collection creation. Reading handle 0, field 0 still gives 11 in collection 0 and 29 in collection 1. [Witness](witness.vive)

```sh
(cd core && lake build nativeC)
export VIVE_STDLIB="$PWD/core/std"
native=core/.lake/build/bin/nativeC
src=ports/defradb/bootstrap_collections
out=$(mktemp -d)
"$native" reference "$src/witness.vive"
"$native" "$src/witness.vive" > "$out/witness.c"
cc -std=c11 -O2 -Icore/runtime "$out/witness.c" -o "$out/witness"
"$out/witness"
```

The reference prints `{"status":"ok","result":127}` and the executable prints `127`. Seven bits cover four fields, the extra row, its absence in the sibling collection, and a missing selector.

The CRUD history updates the left row and deletes and reuses the right handle. Its five field reads are 11, 41, 29, 41 and 83, giving a success mask of 31. A read, update and repeated delete of the vacant right row refuse before reuse. Inspect the sibling's value at the third observation with `"$native" reference "$src/crud.vive" history 11 29 41 83 2`. The result is 29. [CRUD history](crud.vive)

## Ordered read

`collection_next` borrows the collection and finds the first live row at or after `start` in handle order. A zero filter flag includes all live rows. Otherwise, `filter_field` must exist and equal `expected`. Continue at the returned handle plus one.

| Outcome | Returned values |
| --- | --- |
| Projected word exists | `(handle, 1, word)`, including a stored zero |
| Projected field is absent | `(handle, 0, 0)` |
| Missing collection or exhausted scan | Error exit |

The scan witness finds an equality match, deletes its lower neighbor and checks that an unfiltered read reaches handle 1. In the same shell, both probes return 29. [Scan witness](scan.vive) · [Table scan](../bootstrap_owned_table/table.vive)

```sh
"$native" reference "$src/scan.vive"
"$native" reference "$src/scan.vive" observe 2 0 0 1 0 1 0 0 11 29 71 83 2
```
