# Vive Core

Core checks the places a procedure owns or borrows on entry, success and refusal. Surface lowers into the same procedure graph. Reference executes the checked graph, and the native backend emits C from its optimizer plan. The scheduler theorem covers its modeled machine. Native C, host providers and the OS have separate [trust boundaries](DESIGN.md#implementation-boundary).

Use the [package guide](design/packages.md) to build an application or library and the [standard library](std/README.md) to find a checked operation. The [durable key-value server](../examples/durable-kv/README.md) combines file and network I/O with joined workers and a generic map. See [CPU targets and compatibility](../docs/spec/CPU.md) before shipping native interfaces.

Run `./dev check formal` at the repository root for the Lean audit and program checks. The [typing rules](design/explicit-typing.md) explain when a resolved Core graph has a typing and how the checker reconstructs it. Use [proof coverage](design/checked-declarations.md#check-proof-coverage) to inspect one entry or check an entire package.

## Try it

Run these commands from `core/`. Use the Lean version in [lean-toolchain](lean-toolchain). With a standalone distribution, set `LEAN_SYSROOT` to its installation directory and append its `bin` to `PATH` so the system C compiler stays first. The Lean project has no external package dependencies. On macOS arm64 with standalone Lean 4.19, set `MACOSX_DEPLOYMENT_TARGET=14.0` before building so the resulting executables run locally.

```sh
lake build
lake env lean Audit.lean
lake exe vive run examples/service.vive --lost-ack
lake exe vive run examples/service.vive --cancel
lake exe vive run examples/relay.vive
lake exe vive run examples/chain.vive
lake exe vive check examples/double-release.vive
```

The service combines the FIFO, a published cell, an owned buffer and a transaction. A lost acknowledgment reconciles to one finish receipt. Cancellation before the submission produces an abort receipt. The relay sends the word 713 to a worker over a bounded FIFO. The worker writes that word into its owned buffer and the parent reloads it after join. The graph walk returns digest 284 after visiting four nodes. The last command demonstrates the diagnostic for releasing a buffer a second time. The source syntax and the runnable library packages are described in the [examples guide](examples/README.md).

The [Python wheel](../python/README.md) builds packages and exports C without a Lean installation.

Use the [native manual](tools/native.md) to compile standalone programs, export callable C workers or generate Rust bindings. Run `python3 bench/native/check.py` for the native differential fixture; its [guide](bench/native/README.md) explains observation receipts.

The file loader accepts complete Surface modules and `surface {` bodies alongside ordinary Core procedures. The Surface CLI and the package driver use the same Lean body parser, elaborator and lowerer. A framed body keeps its declared Core places. All three routes enter the Core checker and native emitter. [File procedure reference](spec/SPEC.md#file-authored-procedures) · [Surface entry points](../surface/BUILDING.md#choose-the-entry-point)

Run `./dev check source packages tooling differential` to share one compiler build across frontend, separate compilation, debugger, editor and differential tests. Choose any subset for faster iteration. Run `./dev check differential` from the repository root for [seeded differential testing](tests/integration/differential/README.md) across Reference, optimized native workers and a C provider. For breakpoints, stack traces, profiling and sanitizer reports, see [native debugging](design/debugging.md). For checked navigation, completion and body edits, see the [language server](../editors/vive/README.md).

The [checked declarations](design/checked-declarations.md) describe types, permissions and loan origins at each boundary. Use [`inspect` and `coverage`](design/checked-declarations.md#inspect-a-call) to try calls at a source line and see which guarantees are proved for each export. For implementation and specific measurements, see [compiler design](DESIGN.md), the [optimizer guide](tools/optimizer.md) and the [compiler-scaling study](../benchmarks/results/2026-11-14-linear-compiler/README.md).

### Native code generation and handwritten instructions

See [native instructions and module selection](tools/native.md#native-instructions-and-module-selection).

## Import provenance

This core was imported from the completed systems-language work at commit
`2e1614ad189f911498260097195af4cadc0c304f`. Its source namespace, CLI, C symbols
and examples now use Vive names. The original Git history is retained.
Raw benchmark tables, captured C/assembly/IR and experiment diffs are preserved
unchanged and retain their original labels; they are historical measurements,
not new measurements of this import. The parent repository's Python numeric
frontend and research atlas remain available through `../vive`.

For scoped byte-read and standard-library tests, see the [repository test map](../docs/repository-architecture.md#test-locations-and-entry-points).
