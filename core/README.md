# Vive Core

A Core procedure declares what its caller gives it and what the caller gets back on success or refusal. Core checks those contracts on every reachable path. You can write a procedure directly or lower it from Surface. The reference interpreter runs the checked program, and the native backend turns it into C.

## Try it

Install [elan](https://github.com/leanprover/elan#installation) and start a shell with `lake` on your path. In `core/`, elan selects the [pinned Lean toolchain](lean-toolchain). The Lean project has no external package dependencies. On macOS arm64, set `export MACOSX_DEPLOYMENT_TARGET=14.0` before invoking Lake directly. If you use a standalone Lean distribution, set `LEAN_SYSROOT` to its installation directory and append its `bin` to `PATH` so the system C compiler stays first.

From the repository root, run the [two-child buffer example](examples/split-view.vive). Lake builds the compiler on first use.

<!-- vive:run -->
```sh
cd core
lake exe vive run examples/split-view.vive
```

```json
{
  "status": "ok",
  "rows": [
    {"bank": 0, "next": 1, "receipts": [0], "saved": [], "word": null},
    {"bank": 1, "next": 0, "receipts": [], "saved": [], "word": 11}
  ]
}
```

The children write `7` and `11` to disjoint parts of one buffer. After they finish, the parent reads index 1 and releases the buffer. The first row records the release of allocation 0. The second holds the returned word `11`.

Still in `core/`, try `lake exe vive run examples/split-view.vive --allocation-fails`. The program takes its declared `err` exit. Both receipt lists are empty because allocation failed before the children started. To see a *compiler diagnostic*, run `lake exe vive check examples/double-release.vive`. It identifies the parent’s `release packet` after the child has already released it. The [examples guide](examples/README.md) continues with calls, communication and recovery.

## Choose your next step

| Task | Start here |
| --- | --- |
| Write or read a procedure | [Core syntax and contracts](spec/SPEC.md#ordinary-source-and-grammar), [Surface entry points](../surface/BUILDING.md#choose-the-entry-point) |
| Build a program with dependencies | [Packages, builds and tests](design/packages.md), [durable key-value server](../examples/durable-kv/README.md) |
| Find a checked library operation | [Standard library](std/README.md), [inspect a call](design/checked-declarations.md#inspect-a-call) |
| Use Vive from another language | [Python wheel](../python/README.md), [C and Rust bindings](tools/native.md), [supported targets](../docs/spec/CPU.md) |
| Diagnose a source or native failure | [Editor and language server](../editors/vive/README.md), [breakpoints, profiling and sanitizers](design/debugging.md) |
| Understand what the compiler checks | [Follow a procedure through Core](DESIGN.md), [typing rules](design/explicit-typing.md), [proof coverage by entry](design/checked-declarations.md#check-proof-coverage) |
| Change the compiler | [Optimizer guide](tools/optimizer.md), [fixture guide](bench/README.md), [repository test map](../docs/repository-architecture.md#test-locations-and-entry-points), [Core plan](PLAN.md) |

### Native code generation and handwritten instructions

The [native manual](tools/native.md#native-instructions-and-module-selection) shows how to select an instruction implementation for a target. Use the [native differential fixture](bench/native/README.md) to compare returned values and resource receipts with the reference interpreter.

## Import provenance

Core entered Vive from revision `2e1614ad189f911498260097195af4cadc0c304f`. The original Git history and labels in archived tables, generated code and experiment diffs identify the implementation that was measured. To replay arithmetic experiments, use [`./vive numeric`](../docs/numeric-control.md). [Choose a file or package command](../surface/BUILDING.md#choose-the-entry-point) or [update a draft program](../docs/migration.md).
