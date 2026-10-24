# Colang

Colang is an experimental systems language for programs written and maintained by coding agents. Its type system tracks who owns a resource, who may touch its storage, and what each exit owes. This repository contains executable candidate rules in Lean, raw machines that exhibit the bugs those rules should exclude, and small native code generators.

Read the [type-system design](DESIGN.md) for the proposed rules and the experiments that changed them. The largest native exercise is a [parallel batch indexer](bench/pipeline/RESULTS.md) that writes a byte-for-byte comparable result alongside Rust and C++ programs. Smaller probes isolate [native loops and generic code size](bench/RESULTS.md), [frame scanning](bench/scanner/RESULTS.md) and [file-descriptor cleanup](bench/cleanup/RESULTS.md). The [systems exercises](design/expressiveness.md) describe the programs that led to these rules.

## Run the workbench

Install the toolchain in [lean-toolchain](lean-toolchain) with Elan. With a standalone Lean distribution, set `LEAN_SYSROOT` to its installation root and append its `bin` directory to PATH. Keeping the system C compiler first on PATH reproduces the native benchmark configuration. The model has no external Lean packages.

```sh
lake build
lake env lean Audit.lean
lake exe kernelC
lake exe scanC
lake exe pipelineC
```

The build checks the theorems and concrete examples imported by [Colang.lean](Colang.lean). The audit examines their public theorem declarations and checks transitive proof dependencies against the standard Lean axioms. Each emitter prints a native compilation unit. The benchmark runners compile it and the independent reference implementations.

For an example of changing a type rule, start with [closure capture](Colang/Capture.lean). The same raw program exhibits a dangling reference on a reclaimed stack and a silent wrong read when the address is recycled. The final example extracts the single field a closure actually uses and proves that extraction preserves its eventual behavior. For a caller that combines a move, a native loop and two terminal actions, see [the checked array client](Colang/Client.lean).

## Experimental method

Write the intended program and a nearby program that should fail. Define a raw machine on which the failure is observable. Check the rule on both programs and prove a statement about arbitrary programs in the admitted fragment. When the choice affects representation, lower the checked operation and compare native code with the same data, failure behavior and caller obligations. Retain counterexamples that discriminate between designs.

The workbench uses small source calculi. Their individual proofs and the explicit connections between them determine coverage. A parser, OS runtime and whole-language compiler would be further implementations with their own correctness obligations.

The earlier Colang compiler is available at the [original design snapshot](https://flow.apps.openai.org/code/openai/openai/blob/81b6797043bb33dbe82459a21805ccd429ab61c3/DESIGN.md?mode=preview). This project starts from a new implementation.
