# Connections and statements

The checked Vive library bundles a connection with its live statements. Finishing the last statement returns the same connection on both success and refusal, so a caller can recover after SQLite reports an execution error. The standalone project contains the checked clients, the Lean model of the ownership protocol and the C adapter that calls the system SQLite library. [SQLite project and worked example](https://github.com/vive-code-lang/sqlite) · [Core resource rules](../../../std/resource.md) · [Related studies](../README.md)

## Test against your Core checkout

From the Vive repository root, pass the checkout you are editing to the SQLite project's test target. It builds the local compiler, replays the clients on SQLite and checks the Lean model. On Linux, install the pinned Lean toolchain, Python 3.11+, Make, SQLite development headers, GCC 13 with ASan/UBSan and Clang 18. [Lean setup](../../../README.md#try-it)

```sh
sqlite_work=$(mktemp -d)
git clone https://github.com/vive-code-lang/sqlite.git "$sqlite_work/sqlite"
make -C "$sqlite_work/sqlite" test VIVE="$PWD" OUT="$sqlite_work/output"
```

Each native profile reports 13 checked calls, a strict close and two provider controls. In `$sqlite_work/output/gcc.log`, follow each statement from preparation through finalization and check when the issuing connection closes. [Original study and measurements](https://github.com/vive-code-lang/vive/tree/0d2ec4862d4a9201d8c8d13208c0890411f0cb4c/core/design/protocol-obligations/sqlite)
