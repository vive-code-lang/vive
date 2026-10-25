# Vive verified systems core

Vive is an experimental systems language with a Lean-checked core. Every procedure declares the resources it accepts and what comes back on success and failure. The checker infers the state at individual instructions. A caller can keep part of its state private, pass ownership to a worker, and get the worker's declared result back at join.

Lean proves that every finite execution of an accepted core program preserves its library invariants. This covers arbitrary recursion and scheduler choices. The raw machine can really lose an owner, read an uninitialized publication or apply a transaction twice when run unchecked. For an admitted memory executable, the proof counts actual allocations across tasks and call frames and accounts for every one at return or at a synchronous unwind. [Whole-program theorem](Vive/Language.lean) · [Executable guarantee](Vive/Executable.lean) · [Design and scope](DESIGN.md)

The common control language runs recursive graph traversals, stateful indirect calls and the resource-managing host of a parallel batch indexer. A verified compiler from counter machines establishes computational universality under the usual unbounded-storage model. A separate native experiment compares the indexer's generated file, thread, cleanup and scanning code with handwritten C, C++ and Rust on the same output. [Expressiveness proof](Vive/SystemCounters.lean) · [Systems programs](design/expressiveness.md) · [Native measurements](bench/host/RESULTS.md)

Vive ships [checked word collections](std/README.md): a vector/stack, deque/FIFO, hash map and hash set. Their algorithms are written in Vive. [Runnable vector example](examples/collections.vive) · [C++ and Rust timings](bench/collections/RESULTS.md)

## Try it

Run these commands from `core/`. Use the Lean version in [lean-toolchain](lean-toolchain). With a standalone distribution, set `LEAN_SYSROOT` to its installation directory and append its `bin` to `PATH` so the system C compiler stays first. The Lean project has no external package dependencies.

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

```sh
lake exe nativeC examples/chain.vive > /tmp/vive-chain.c
clang -std=c11 -O2 -pthread -Ibench/native /tmp/vive-chain.c bench/native/runtime.c -o /tmp/vive-chain
/tmp/vive-chain
python3 bench/native/check.py
python3 bench/collections/check.py
```

The ordinary C backend lowers checked System programs. The benchmark's specialized host emitter lowers the checked indexer plan and its kernel. Native conformance compares return values, bank identities and release histories against the raw machine and independent oracles. On an ordinary compiled table walk, Vive was 10% slower than Rust and C++ for 8,191 loads. At 4,194,303 loads its paired ratios were 1.001× Rust and 0.987× C++. The Vive application object used 593 instruction bytes versus 416 and 417. The Lean theorem ends at the modeled machine. The C rendering, OS adapters, compiler and hardware have their own evidence. [Ordinary lowering](Vive/Native.lean) · [Table walk](bench/ordinary/RESULTS.md) · [Generated host](Vive/HostC.lean) · [Benchmark and fault data](bench/host/RESULTS.md)

The earlier Vive compiler is available at the [original design snapshot](https://flow.apps.openai.org/code/openai/openai/blob/81b6797043bb33dbe82459a21805ccd429ab61c3/DESIGN.md?mode=preview).

## Import provenance

This core was imported from the completed systems-language work at commit
`2e1614ad189f911498260097195af4cadc0c304f`. Its source namespace, CLI, C symbols
and examples now use Vive names. The original Git history is retained.
Raw benchmark tables, captured C/assembly/IR and experiment diffs are preserved
unchanged and retain their original labels; they are historical measurements,
not new measurements of this import. The parent repository's Python numeric
frontend and research atlas remain available through `../vive`.
