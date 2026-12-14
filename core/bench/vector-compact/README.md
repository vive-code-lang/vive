# Typed in-place compaction

A `compact<T>` owns a vector's backing allocation and its two live regions. Processed survivors occupy the front, unread elements occupy the end, and the intervening slots are vacant. Its operations require no allocation and allow elements with outstanding settlement obligations.

| Operation | Effect |
|---|---|
| `compact.open(cur, vec)` | Moves the vector into a vacant cursor with every original element unread. |
| `compact.next(cur, item)` | Moves the first unread element to a vacant caller slot. Exhaustion preserves the cursor and output. |
| `compact.keep(cur, item)` | Transfers a live item into the next vacant slot. If none is available, the caller retains the item. |
| `compact.last(ref, cur)` | Borrows the last kept element. An empty kept prefix leaves the output vacant. |
| `compact.close(vec, cur)` | Transfers the original buffer when there are no holes or no unread elements. Otherwise the cursor stays live and the output stays vacant. |
| `compact_finish<T>` | Checked library procedure that carries unread owners into vacancies and closes the cursor. |

In the [typed probe](trace.vive), `scan` uses `if try compact.last(last, cur)`
to inspect the last survivor. The `using` scopes end both its field loan and the
parent loan before the next transfer. `abandon` tests normal disposal and fault
unwinding with a partially consumed cursor.

A live reference excludes advancement, insertion, close and destruction. Closing retains the original capacity. Destroying a cursor requires a disposable element type and settles only the kept and unread elements. The library finishes a separated cursor by taking and keeping one unread owner at a time. The Lean model proves that this loop returns exactly the kept prefix and unread suffix in order for every cursor. The native close checks two indices and transfers the existing buffer descriptor. [Checked finish](../../std/compaction.vive) · [Compaction model](../../Vive/Core/Compaction.lean)

```sh
CC=clang python3 bench/vector-compact/check.py
CC=gcc python3 bench/vector-compact/check.py --sanitize
```

The suite checks 6,160 histories covering empty and exhausted cursors, early finish with overlapping suffixes, replacement with independent owners, failed keeps, refused allocation, and disposal or fault with a partially consumed input. The allocator tracks original addresses through each release. Forty ordinary exits and eight exceptional exits also run in the interpreter. Eight invalid sources exercise loan, type, vacancy and protocol-obligation checks.
