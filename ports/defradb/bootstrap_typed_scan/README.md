# Typed collection queries

Use this interface to scan the bounded typed collection and borrow projected fields. The native witness below exercises the query directly; the [typed client](../bootstrap_typed_client/README.md) supplies a request protocol. `typed_scan_open` accepts a local start handle, a public limit, an operation, a filter slot, a borrowed field representing the schema's declared scalar type, and an owned operand. Operation 0 lists all live rows. Operation 1 tests equality. Unsupported operations and non-null operands of the wrong declared type take the ordinary error exit and leave the operand with the caller. A successful open moves the operand into the cursor. Null is a valid equality operand for nullable fields. A public limit of zero means unlimited. [Checked query](scan.vive)

`typed_scan_next` returns a `found` word and a local handle. A hit has `found = 1`. Exhaustion has `found = 0`, and the caller discards the accompanying zero handle. Calling it again after exhaustion yields the same outcome. Rows appear in ascending occupied-handle order from the inclusive start. Each hit consumes one unit of a positive limit. An empty collection exhausts immediately.

A null predicate selects an absent slot or an occupied null. For a non-null predicate, those rows are skipped. A non-null resident with the wrong kind reports an error at that row. Booleans, signed integer bits and UTF-8 text compare only against their declared kind. Text compares by byte sequence and exact length. Integer zero and Boolean false have separate types. [Field comparisons](../bootstrap_typed_fields/fields.vive)

After a hit, `typed_scan_project` borrows the requested stored field. An absent slot takes its error exit. An explicit null succeeds and the returned Field answers `read_null`. Integer, Boolean, text length and individual UTF-8 byte reads use the existing field methods. The collection and cursor retain ownership throughout. [Borrowed projection](scan.vive) · [Executable histories](witness.vive)

The example uses the checked compiler to emit an ordinary native entry. From the Vive repository root, with `nativeC` built, run the following.

```sh
src=ports/defradb/bootstrap_typed_scan
out=$(mktemp -d)
core/.lake/build/bin/nativeC export "$src/witness.vive" scan_probe vive_typed_scan > "$out/scan.c"
cc -O2 -std=c11 -Icore/runtime "$out/scan.c" "$src/example.c" -o "$out/example"
"$out/example"
```

The example's null-equality query matches both rows and prints presence 1 for the resident null, then 0 for the absent slot. Go's public projection renders both as JSON null. Local handles are limited to the existing collection and have no correspondence to a Defra document ID. [Example](example.c)
