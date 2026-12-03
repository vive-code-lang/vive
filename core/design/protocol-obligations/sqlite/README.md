# Connections and statements

An ordinary Vive library makes closing a SQLite connection while one of its statements is live a source error. Preparing the first statement moves the acquired `Database` into `Queries<Statement>`. Pushing another statement retains that same database in `Queries<More<Statement>>`. The library can step a statement, swap neighbors and finish them out of acquisition order. Finishing the last statement returns the stored database on both outcomes. Both runtime databases in the client have the same source type. There are no client lifetime annotations or runtime instance tags. [Library](database.vive) · [Clients](client.vive)

## Follow a statement back to its connection

Install the [pinned Lean toolchain](../../../README.md#try-it). From `core/`, run `lake build vive nativeC`. The [native replay](check.py) links the system SQLite library. It needs Linux, SQLite development headers, GCC 13 with ASan/UBSan and Clang 18. The optional [layout report](layout.py) also uses GNU binutils.

```sh
study=design/protocol-obligations/sqlite
out=$(mktemp -d)
lake env lean "$study/Statements.lean"
python3 "$study/check.py" --vive .lake/build/bin/vive \
  --native .lake/build/bin/nativeC --runtime runtime --out "$out"
python3 "$study/layout.py" "$out" runtime
```

The native replay reports `13 checked calls, strict close and both provider controls` for each profile. In `$out/gcc.log`, follow a statement ID from `prepare` through `finalize` and then find the issuing connection's `close`. In `native-busy`, the first close reports code 5 (`SQLITE_BUSY`). A later close succeeds after the statement is finalized. The layout command reads the emitted C from the same directory and prints fresh sizes. [Core resource rules](../../../std/resource.md) · [Other phase studies](../README.md)

## Which handle survives a refusal?

SQLite finalize consumes its statement even if it reports an earlier execution error. A strict close refusal instead retains the still-open connection. SQLite also exposes a deferred close that can mark the connection unusable until its last native child is destroyed. The checked test clients complete the strict close. The adapter reads SQLite's statement backpointer for the test observer only. Every nested prepare receives the connection from the checked aggregate. [SQLite finalize](https://www.sqlite.org/c3ref/finalize.html) · [Close](https://www.sqlite.org/c3ref/close.html) · [Parent lookup](https://www.sqlite.org/c3ref/db_handle.html)

Lean proves that after any finite trace the recovered connection is the one originally acquired. For each statement identity, the number of prepares minus finalizations equals the number of live occurrences, including when a finalization reports failure. A strict close therefore settles all statements issued in the trace. These two properties hold for any modeled provider issuance relation. A third theorem establishes that each live statement belongs to the original connection **if native prepare honors its supplied database**. The proof covers the public protocol model. Refinement of the Core interpreter and native provider remains open. [Statements.lean](Statements.lean)

## Which mistakes get caught?

The checker rejects closing through a query, reusing the moved connection, abandoning a statement, and extracting the private fields from another module. On Linux the direct C control really does receive `SQLITE_BUSY` for premature strict close. The live statement can still read its row and the connection closes after finalization. The checked adapter exposes this retaining result separately from the consuming result of finalize. [Native controls and replay](check.py)

The earlier library recovered a connection from a statement through a native lookup. Substituting the most recently opened database at that one lookup made the same typed client return 47 instead of 11 with every resource released. In the current implementation the same replacement gets zero calls and the client returns 11. A second control deliberately makes native prepare ignore its actual database argument. This recreates the wrong row while both connections still close. Retaining the root removes the lookup obligation and leaves a precise obligation at the foreign constructor. [Earlier implementation](https://github.com/vive-code-lang/vive/tree/2e9bfb4947fda2a7cc88114f439abbe9ffd8fcdc/core/design/protocol-obligations/sqlite) · [Provider substitutions](wrong_parent.c)

## What ran

In the [recorded study](https://github.com/vive-code-lang/vive/tree/6767c78f481bdcd1f9d004e2e6e0235400b6a15f/core/design/protocol-obligations/sqlite) on x86-64 Linux with SQLite 3.45.1, `07ba336` and `9187b7a` emitted identical C for all three public entries. GCC 13 and Clang 18 at `-O3`, and GCC ASan/UBSan, executed all 13 checked cases and three controls per compiler/profile. The system SQLite library was outside sanitizer instrumentation.

- Two same-typed databases held 11 and 47. The client kept two statements live on the first and one on the second in both orders of the database values. Another case opened three statements on one database, finalized them in issuance order 2, 3, 1 and read the expected 59, 60, 59 along the way. Traces pair every statement with its issuing database and every acquisition with one release.
- Malformed SQL refused prepare. A real SQLite integer overflow made both step and finalize report an error. In both cases the checked client reused the original connection and read 99.
- The public API keeps statements in one owned aggregate per connection. Independent escaping statements with a separately usable parent, or a runtime-selected number of live statements, need a different representation.

## Representation

The old bottom marker occupied one byte plus padding. The new representation uses that space for the acquired database and contains one machine word per live statement. On this ABI a one-statement aggregate is 16 bytes and a two-statement aggregate is 24 bytes in **both** implementations.

| Whole generated object text at `-O3` | Earlier lookup | Retained database |
|---|---:|---:|
| GCC, two-connection client | 885 B | 848 B |
| Clang, two-connection client | 741 B | 710 B |
| GCC, recovery client | 313 B | 287 B |
| Clang, recovery client | 227 B | 224 B |

The numbers include any private workers in the translation unit. The generated client objects have no allocator imports. SQLite performs its own allocations. These are code and storage sizes for the two common clients. No throughput was measured.

