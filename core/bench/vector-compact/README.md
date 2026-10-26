# Typed in-place compaction

A `compact<T>` owns a vector's backing allocation and its two live regions. Processed survivors occupy the front, unread elements occupy the end, and the intervening slots are vacant. Its operations require no allocation and allow elements with outstanding settlement obligations.

| Operation | Effect |
|---|---|
| `compact.open cur vec` | Moves the vector into a vacant cursor with every original element unread. |
| `compact.next cur item` | Moves the first unread element to a vacant caller slot. Exhaustion preserves the cursor and output. |
| `compact.keep cur item` | Transfers a live item into the next vacant slot. If none is available, the caller retains the item. |
| `compact.last ref cur` | Borrows the last kept element. An empty kept prefix leaves the output vacant. |
| `compact.finish vec cur` | Returns the vector, preserving the kept prefix and any unread suffix. If necessary, the unread suffix shifts once across the gap. |

A live reference excludes advancement, insertion, finish and destruction. Closing the cursor retains the original capacity. Destroying one requires a disposable element type and settles only the kept and unread elements. The [Lean model](../../Vive/Values/Compaction.lean) proves conservation on take and keep, preservation of the initialized extent, and equivalence of opening then immediately finishing. The reference interpreter executes those modeled transitions. Native code transfers concrete typed values and closes the gap with one overlap-safe move. [Runtime](../../runtime/values.h)

```sh
CC=clang python3 bench/vector-compact/check.py
CC=gcc python3 bench/vector-compact/check.py --sanitize
```

The suite checks 6,100 histories covering empty and exhausted cursors, early finish with overlapping suffixes, replacement with independent owners, failed keeps, refused allocation, and disposal or fault with a partially consumed input. The allocator tracks original addresses through each release. Thirty-nine ordinary exits and eight exceptional exits also run in the interpreter. Eight invalid sources exercise loan, type, vacancy and protocol-obligation checks.
