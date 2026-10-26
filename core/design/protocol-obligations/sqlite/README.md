# Connections and statements

An ordinary Vive library can make closing a SQLite connection while one of its statements is live a source error. Preparing the first statement moves the `Database` into `Queries<Bottom>`. Preparing another statement moves that value into `Queries<Queries<Bottom>>`. The caller can step the current statement, swap two neighbors, or finish either of those two first. Finishing the last statement restores the connection. Both databases in the example have the same source type. No lifetime or instance names appear in the client. [Library](database.vive) · [Two-connection client](client.vive)

The adapter gets the issuing connection from the actual statement **before** calling `sqlite3_finalize`. Finalize consumes the statement even when it returns an earlier execution error. On either result the library returns the remaining statements or the original database. A strict `sqlite3_close` refusal has different ownership semantics and returns the still-open database. The library also exposes SQLite's separate deferred close operation. [SQLite parent lookup](https://www.sqlite.org/c3ref/db_handle.html) · [Finalize](https://www.sqlite.org/c3ref/finalize.html) · [Close](https://www.sqlite.org/c3ref/close.html)

Lean proves two properties of the public operations for every finite trace. Every live statement belongs to the initial connection. For each statement identity, preparations minus finalizations equal the number of live occurrences, including when a finalization reports failure. A successful strict close therefore discharges every statement issued in that trace. The model assumes that native prepare and parent lookup agree on the issuing connection. The proof covers this protocol model. Connecting these transitions to the Values interpreter and to the native provider remains open. [Statements.lean](Statements.lean)

## What ran

On x86-64 Linux with SQLite 3.45.1, `07ba336` and `9187b7a` emitted identical C for both public exports. GCC 13 `-O3`, Clang 18 `-O3`, and GCC ASan/UBSan ran the generated code against the system library. Each compiler/profile pair ran 12 supported-client invocations and two negative controls. One control calls strict close directly with a live statement. The other replaces one native parent lookup with the latest open connection.

- Two databases held different values, 11 and 47. The client kept two statements live on the first and one on the second. It recovered the expected rows in both database orders, including a path that finalized the older statement first. When malformed SQL prevented prepare, or a real integer overflow caused both step and finalize to fail, the caller recovered the original connection and read from it again.
- The direct C close returned `SQLITE_BUSY`. The statement remained readable and strict close succeeded after finalization. Traces matched each statement to its issuing handle and every acquired handle to exactly one release. The system SQLite library was outside sanitizer instrumentation.
- With the wrong native parent, the same generated client read 47 from a nested statement that should have returned 11. All resources still closed. The caller's source cannot repair a false provider declaration. [Fault injection](wrong_parent.c)
- Four source misuses were rejected at their respective operations. They attempted to close through a query, reuse the moved connection, forget a statement, or unpack another module's private fields. [Replay](check.py)

## Representation

At this ABI the generated C stores one query in 16 bytes and a nested pair in 24. The empty bottom marker occupies one byte and forces alignment padding. A diagnostic build using the compilers' zero-sized-struct extension reduced the sizes to 8 and 16 bytes. Across both compilers the two optimized exports and their private workers had identical `.text` and call relocations before and after this change. The generated clients had no allocator imports. SQLite still performs its own allocations. These are layout and machine-code observations on local values. Storing queries in arrays would retain the measured layout difference. No throughput measurement was made.

The public API keeps statements in one owned aggregate per connection. Neighbor swapping permits a different completion order. Independent escaping statements with a separately usable parent, or a runtime-selected number of live statements, need another representation. The native two-connection control establishes identity for this API without a runtime registry in Vive.

From `core/`, with SQLite development headers, GCC 13, Clang 18 and the pinned Lean toolchain available, run the following commands.

```sh
lake env lean design/protocol-obligations/sqlite/Statements.lean
python3 design/protocol-obligations/sqlite/check.py --vive .lake/build/bin/vive \
  --native .lake/build/bin/nativeC --runtime runtime --out /tmp/vive-sqlite-statements
python3 design/protocol-obligations/sqlite/layout.py /tmp/vive-sqlite-statements runtime
```
