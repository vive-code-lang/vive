# Typed collection queries

The scan cursor walks a [typed collection](../bootstrap_typed_collection/README.md) in local handle order. Open it once, advance until exhausted, and borrow fields from each matching row. [Scan implementation](scan.vive)

1. `typed_scan_open` takes an inclusive start handle, limit, operation, filter slot, borrowed field describing the declared kind, and owned operand. Operation 0 lists live rows. Operation 1 filters by equality. A successful open takes ownership of the operand. An unsupported operation or non-null operand of the wrong kind fails before scanning and returns ownership to the caller.
2. `typed_scan_next` returns `(found, handle)`. When `found = 1`, handle 0 is a valid hit. When `found = 0`, ignore the handle. An empty or exhausted scan keeps returning `(0, 0)`. A positive limit counts hits. Limit zero scans to the end.
3. `typed_scan_project` borrows the requested field from the matched row. Use its typed projection for the integer, Boolean, text length or individual UTF-8 bytes. The collection retains the stored field.

## Filter on null and inspect presence

| Stored field | Matches null | Projection |
| --- | --- | --- |
| Absent | Yes | Takes the error exit |
| Explicit null | Yes | Returns a field whose `read_null` succeeds |
| Non-null | No | Returns the stored field |

A non-null operand skips absent and null fields. Encountering a non-null field of the wrong kind fails the scan at that row. Text equality compares the exact byte sequence and length. [Field comparisons](../bootstrap_typed_fields/fields.vive)

From the Vive root, build the exporter with `(cd core && lake build nativeC)` using the [Core toolchain](../../../core/README.md). Run the null-equality example with a C compiler. [Witness](witness.vive) · [C caller](example.c)

<!-- vive:run -->
```sh
src=ports/defradb/bootstrap_typed_scan
out=$(mktemp -d)
VIVE_STDLIB="$PWD/core/std" core/.lake/build/bin/nativeC export "$src/witness.vive" scan_probe vive_typed_scan > "$out/witness.c"
cc -std=c11 -O2 -Icore/runtime "$out/witness.c" "$src/example.c" -o "$out/example"
"$out/example"
```

```text
row 0, projection present 1
row 1, projection present 0
```

Row 0 holds null and row 1 lacks the selected field. Both match the predicate. For the same distinction in a framed reply, see the [typed client query](../bootstrap_typed_client/README.md#ordered-query).
