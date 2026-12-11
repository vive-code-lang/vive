# Vive documentation

[Write your first program](first-program.md). Run a Surface function, replace its loop with a formula and see how the range of an intermediate value affects the result. If you already have a program, [choose the command for your source file or package](../surface/BUILDING.md#choose-the-entry-point).

Upgrading from draft 490? [Migrate your source and build commands](migration.md).

## Write a program

[**Writing Vive**](agent-guide.md) is a standalone reference for coding agents and offline reading. It includes complete programs and shows what callers keep on each exit. Give the agent the raw Markdown followed by the task. On the manual site, choose **Read source**. If a tool truncates the text, load consecutive sections through **Maintain this file**.

[Surface](../surface/README.md) is the language you use to express a calculation or a procedure. It lowers supported programs to [Core](../core/README.md), which checks calls and ownership and can interpret the program or generate native code.

- Look up a construct in the [Surface specification](../surface/spec/SPEC.md). For the rules that govern a lowered procedure, use the [Core specification](../core/spec/SPEC.md).
- Find a reusable operation in the [Surface library](../surface/std/README.md) or the [Core library](../core/std/README.md).
- [Reuse a declaration or algorithm](../surface/SYNTAX.md#reuse-a-declaration) when several procedures repeat the same calls, fields or traversal.
- [Inspect a call](../core/design/checked-declarations.md#inspect-a-call) to see which inputs a procedure needs and what it returns on each outcome. [Edit its body](../surface/EDITING.md) or [set up the language server](../editors/vive/README.md).
- Browse the [runnable examples](../examples/README.md). The [key-value server](../examples/durable-kv/README.md) includes a client and exercises recovery after a restart.

## Build and integrate

| Goal | Guide |
| --- | --- |
| Build a standalone executable or export a function with runtime inputs | [Surface build and export](../surface/BUILDING.md) |
| Link several modules, declare dependencies and test a project | [Packages](../core/design/packages.md) |
| Compile a library from Python or stage sources for a C or C++ build | [Python wheel](../python/README.md) |
| Call a Core procedure from C or Rust | [Native workers and bindings](../core/tools/native.md) |
| Investigate a native failure or slow operation | [Debugging and profiling](../core/design/debugging.md), [benchmark suite](../benchmarks/README.md) |
| Check compatibility or adapt an existing application | [CPU targets](spec/CPU.md), [application ports](ports.md) |

## Develop the compiler

Use the [repository map](repository-architecture.md) to find the implementation and the smallest test that exercises a change. For work that crosses the frontend boundary, read the [Surface–Core interface](../surface/CORE_INTERFACE.md) and [Core design](../core/DESIGN.md). The [Lean specification](../proofs/lean/README.md) links the language contracts to individual theorems and their assumptions. Use [proof coverage](../core/design/checked-declarations.md#check-proof-coverage) to see which guarantees apply to a procedure.

- Find planned work in the [Surface plan](../surface/PLAN.md) and [Core plan](../core/PLAN.md). The [Surface checkpoint](../surface/STATE.md) has the context for resuming that work.
- Follow the [contributor instructions](../AGENTS.md) and [coordination workflow](agent-coordination.md) when sharing a change. For artwork and UI, use the [design guide](design/DESIGN.md).

## Which document to update

The [documentation standard](documentation.md) maps a change to the guide its readers use and explains how to test the published example. For a language rule, follow [paired specification maintenance](spec/README.md). For a recorded run, follow [artifact publishing and restoration](artifacts/README.md).

## Research and historical results

Use the [research index](research/README.md) for proposals and their evidence, the [Surface research guide](../surface/RESEARCH.md) for authoring studies, and the [benchmark history](../benchmarks/HISTORY.md) for past measurements. The [feasibility atlas](vive/index.md) records Vive’s original design. The [numeric control](numeric-control.md) explains how to run the independent arithmetic compiler used in that research.

## Read offline

From the repository root, run `make setup` after cloning or updating the [documentation dependencies](../requirements.txt). Run `./vive docs` and open [localhost:8787](http://localhost:8787). Press Ctrl+C to stop the server. To write the static reader to `site/`, use `./vive docs --build-only`.

In **Search docs**, type a rule ID such as `VC-013` to open that rule in
either specification. Search for a heading such as **Check what the reader
sees** to jump to that section of a guide.
