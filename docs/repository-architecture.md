# Repository architecture and test ownership

Surface resolves the names, types and ownership rules in a source program. It lowers each supported procedure to Core, whose checker binds operations to the places they read, borrow or write. Two consumers use the resulting graph. Reference executes the graph directly. The native compiler optimizes the procedures reachable from an entry and emits C. If the two executions disagree, the checked graph is the place to start comparing them.

Use the [module map](#module-map) to find the owner of a change and the [test map](#test-locations-and-entry-points) to exercise its clients. For the language rules, consult the [Surface](../surface/spec/SPEC.md) and [Core](../core/spec/SPEC.md) references.

## Choose the entry point

Run checkout commands from the repository root. The [command dispatcher](../python/vive/commands.py) selects the same file and package operations in a checkout and in the installed wheel.

| What you have | Start here | What runs |
| --- | --- | --- |
| Surface or Core source | `./vive check FILE` | The [file loader](../core/Vive/Compiler/Load.lean) reads the import closure. [Source admission](../core/Vive/Compiler/Check.lean) links its declarations and checks their frames. |
| A Surface module or a client with an explicit library | `./vive surface check FILE [--core-library LIB]` | The [Surface driver](../surface/BUILDING.md) reports the profile and whether it checked the lowered graph. |
| A project with a `vive.toml` | `./vive check DIRECTORY` | The [package driver](../core/design/packages.md) resolves dependencies and implementation choices. |
| A C or C++ project consuming a Vive package through an installed wheel | `python -m vive.stage PACKAGE OUTPUT` | The [Python distribution](../python/README.md) stages generated C, headers and runtime sources for the host build. |
| An arithmetic experiment in `examples/domains/` | `./vive numeric check examples/domains/kernel.vive` | The independent [Python numeric frontend](../experiments/compiler.py) checks the experiment. |

## Follow one result from source to native code

Use Python 3.11+, the [Core toolchain](../core/lean-toolchain) and a C compiler. The [setup guide](../core/README.md#try-it) explains how to select Lean. From the checkout root, probe the [sum example](../surface/spec/examples/sum.vive) with an independently computed result. For input 10 the sum is 1 + 2 + … + 10 = 55.

<!-- vive:run -->
```sh
./dev probe --surface surface/spec/examples/sum.vive sum_to 10 --expect '{"status":"ok","result":55}'
```

The [probe](../scripts/probe.py) prints a JSON report. Both `reference` and `native` should contain `{"status":"ok","result":55}`. The command fails if either disagrees with the expected result. It prints the location of a new directory with the intermediate files. Open them in execution order to locate the first divergence.

| Stage | Inspect | Question |
| --- | --- | --- |
| Surface export | `entry.vive` and `source-map.json` | Which Core instructions implement the authored loop? |
| Core admission | `entry.vir` | Which graph and inputs can you replay after changing a pass? |
| Reference and native execution | `report.json` and `entry.c` | Did each execution produce the expected status and result? Which worker did the C compiler receive? |

A successful comparison covers this input. For an optimizer change, replay the saved case with one pass disabled and inspect the generated C. For a proof claim, inspect the declarations and assumptions that cover the operation. [Optimizer workflow](../core/tools/optimizer.md) · [Proof coverage](../core/design/checked-declarations.md)

## Module map

The Surface implementation is under `core/Vive/Surface/`. The top-level `surface/` contains the command wrapper, host tools, libraries and tests. Follow the representation that crosses each boundary when choosing where to edit.

| Change | Implementation | What crosses the boundary |
| --- | --- | --- |
| Parse syntax or report a source location | [Expressions](../core/Vive/Surface/Syntax.lean) and [declaration headers](../core/Vive/Source/Headers.lean) | Tokens retain their path, line and column. |
| Change file imports or the names visible in a procedure | [File loader](../core/Vive/Source/Module.lean), [captured files](../core/Vive/Source/Module/Files.lean), [header binding](../core/Vive/Source/Module/Binding.lean) | Each file retains its ordered import paths and local aliases. The [module reader](../core/Vive/Source/Module/Reader.lean) uses those scopes both at first load and on replay. |
| Resolve a name, infer a type or check a source obligation | [File scope](../core/Vive/Source/Module/Binding.lean), [frame lowering](../core/Vive/Surface/Frame/Statements.lean) and [Core checking](../core/Vive/Compiler/Check.lean) | All source tools share the same declarations and call targets. |
| Lower a body or adapt a signature | [body reader](../core/Vive/Source/Bodies.lean), [logical declarations](../core/Vive/Surface/Frame/Logical.lean), [frame expressions](../core/Vive/Surface/Frame/Expressions/Lower.lean), [exports](../core/Vive/Surface/Export.lean) | Value and call emitters lower each framed expression into the caller’s places. An explicit export renders the selected entry and its helpers with a source map. |
| Change the representation of an instruction | [Source declarations](../core/Vive/Core/IR/Declarations.lean), [resolved operations](../core/Vive/Core/IR/Operation.lean), [checked program](../core/Vive/Core/IR/Program.lean) | Each checked procedure retains the source declaration alongside instructions that refer to slot indices. Reference and native planning share this representation. |
| Check loans, grants or the state on return | [Linked declarations](../core/Vive/Frontend/Linked.lean), [checker](../core/Vive/Core/Check.lean), [loader](../core/Vive/Compiler/Load.lean) | The checker admits a graph with actual slots for each call and obligations on success and refusal. |
| Change modeled execution | [Reference entry](../core/Vive/Compiler/Reference.lean), [frame machine](../core/Vive/Core/Reference/Machine/Execution.lean), [primitive operations](../core/Vive/Core/Reference/Primitive/Execution.lean), [scheduler certificate](../core/Vive/Compiler/Scheduler.lean) | Positional file runs, typed file calls and editor observations [reuse closed concrete bodies](../core/Vive/Core/KeyLower.lean) when every instruction survives specialization. The package runner specializes and rechecks the link. Both use the same [Reference host entry](../core/Vive/Core/Reference/Host.lean). The certificate covers the operations represented by its scheduler model. |
| Change a native optimization | [SSA builder](../core/Vive/Core/SSA/Build.lean), [call and return signatures](../core/Vive/Core/SSA/Signatures.lean), [allocation proofs](../core/Vive/Core/SSA/Allocation.lean), [pass pipeline](../core/Vive/Core/Optimize/Pipeline.lean), [worker preparation](../core/Vive/Core/Native/Prepare.lean) | SSA names slot contents across branches and loops while a loan refers to a place. The selected bounds and loop plans guide C emission. |
| Change a host ABI | [Native exports](../core/Vive/Compiler/Native.lean), [C declarations](../core/runtime/vive_abi.h), [Rust bindings](../core/Vive/Core/Native/BorrowedABI.lean), [Python bindings](../python/vive/__init__.py) | An export defines the callable signature and ordinary exits. The host supplies storage. |
| Build or link a package | [Package sources](../core/Vive/Surface/Package/Sources.lean), [checked recipes](../core/Vive/Compiler/Package/Recipes.lean), [native build](../core/tools/packages/native.py), [toolchain](../core/tools/packages/toolchain.py) | Lean selects workers and records how to render them. Python compiles the changed [translation units](../core/tools/packages/units.py), assembles [public headers](../core/tools/packages/headers.py) and links the requested products. |
| Change a package encoding | [Source headers](../core/Vive/Compiler/Package/Codec/Source.lean), [Core declarations](../core/Vive/Compiler/Package/Codec/Declaration.lean), [provider contracts](../core/Vive/Compiler/Package/Codec/Provider.lean), [instructions](../core/Vive/Compiler/Package/Codec/Instruction.lean), [archive proofs](../proofs/lean/ViveProofs/Packages/Codec/Archive.lean) | The [image codec](../core/Vive/Compiler/Package/Image.lean) serializes a [checked unit](../core/Vive/Compiler/Package/Unit.lean). Provider contracts and instructions share the [floating-point expression codec](../core/Vive/Compiler/Package/Codec/Floating.lean). [Frame conversion](../core/Vive/Compiler/Package/Frames.lean) rebuilds SSA when a consumer opens a body. [Surface templates](../core/Vive/Compiler/Package/Codec/Template.lean) travel with the package metadata. |
| Change an editor or agent query | [Authoring projections](../core/Vive/Surface/Authoring.lean), [editor server](../core/Vive/Editor/Server.lean), [host tools](../surface/tools/), [editor guide](../editors/vive/README.md) | The compiler supplies checked declarations and diagnostics for a source snapshot. Host tools handle file access and applying edits. |
| Add a library operation or OS adapter | [standard library](../core/std/README.md), [protocol adapters](../core/Vive/Std/), [native runtime](../core/runtime/) | Library callers see the typed operation. The adapter implements the protocol against host storage, allocation or OS resources. |
| Integrate an application | [Application repositories](ports.md) | Each project builds a pinned Vive compiler and tests its host bindings through the public caller. |
| Measure a change | [Benchmark suite](../benchmarks/README.md), [case policy](../benchmarks/POLICY.md) | The workload defines matched inputs, observable outputs and the timing boundary. |

The [Lean specification](../proofs/lean/README.md) imports the Core compiler with its pinned toolchain. Its [certificate reader](../proofs/lean/ViveProofs/Specification.lean) checks an entry selected from a Surface module, captured files or a package. Follow the [contract index](../proofs/lean/README.md#find-a-language-contract) for individual theorems.

## Iterate on the compiler

From the checkout root, `./dev build --changed` builds modified, staged and new Lean modules and their imports. It selects the named modules and submodule trees in the [Core](../core/lakefile.toml) and [proof](../proofs/lean/lakefile.toml) Lake manifests, including unit, integration and standard library clients. For example, `core/std/tests/sync/Arena.lean` selects `+std.tests.sync.Arena`. A named target uses its own source directory, so `core/tests/integration/integers/Rendered.lean` selects `+integers.Rendered`.

To build a compiler module and a proof that uses it together, run `./dev build core/Vive/Compiler/Coverage/Input.lean proofs/lean/ViveProofs/Supplied/Snapshot.lean`. A change to a shared declaration also needs a build of its consumers.

To build the modules Lean last recorded as defining or using a declaration, run `./dev build --uses Vive.Core.Reference.gatherArgs`. Use the name in the defining namespace. Lean records that name even when the client uses a shorter spelling or a re-export. Repeat `--uses` to include more declarations or add `--changed` to include new and edited files.

The search reads this checkout’s compiled `.ilean` indexes for the same source trees and named modules as `--changed`. The results reflect the last build of each module. They omit unbuilt modules, deleted files, unrecorded uses and clients outside that selection. Before renaming `gatherArgs`, run `./dev build --list --uses Vive.Core.Reference.gatherArgs` to find the files to edit. `--list` prints the selected paths and Lake targets one per line without rebuilding or replacing the indexes. It also works with `--changed`.

You can also build a registered Lean client by path, including names with hyphens. For example, `./dev build core/examples/check-service.lean` builds the [service example](../core/examples/check-service.lean). Use `./dev check formal --test core/examples/check-service.lean` to replay it even when the build is up to date.

Select an executable with `./dev build nativeC` or `./dev build surfaceCompiler`. Use `./dev build` for the [default tools](../dev), or go straight to `./dev check` with the suites that exercise the change. The driver builds their prerequisites in the same Lake cache. Core checks use the checkout’s `.venv/bin/python` when present. Linked worktrees can also use the main checkout’s environment. Without either environment, including in a source archive, the checks use the Python that started `./dev`. Pass `./dev --lake /path/to/lake` before the subcommand to select a toolchain explicitly.

The [Lean rebuild study](../benchmarks/studies/core/lean_rebuild.py) edits a disposable copy of a Git revision. With the pinned Lake on `PATH`, run `python3 benchmarks/studies/core/lean_rebuild.py HEAD --cases call ssa`. Each row reports elapsed time until the edited module and the selected tools are ready, total CPU seconds used by Lake and its children, and the number of jobs and native objects rebuilt. The first row lists the selected targets. To measure a single tool, add `--tools nativeC`. To measure the Core driver with its optional proof reader, use `--tools vive viveCoverage`.

### Keep a compiler edit local

Import the Lean module that defines the type or operation you need. Lake rebuilds downstream importers even if they use only a small part of the changed module. The [header reader](../core/Vive/Source/Imports.lean) discovers imports and the declared module name. [Source.Paths](../core/Vive/Source/Paths.lean) contains path operations.

[Package.Manifest](../core/Vive/Surface/Package/Manifest.lean) collects source paths and records which module owns each file. [Package.Sources](../core/Vive/Surface/Package/Sources.lean) binds each implementation to a declaration in its own module.

A package can reach the same dependency through several paths. The [linker](../core/Vive/Compiler/Package/Imports.lean) compares [typed declarations](../core/Vive/Compiler/Package/Normalized/Declarations.lean) using the words stored for each source instruction. If you change an archive field, check the [comparison proofs](../proofs/lean/ViveProofs/Packages/Codec/Write.lean). They use each type’s reader and writer to show that the comparison agrees with equality of the encoded Lean JSON values.

[Package method linking](../core/Vive/Compiler/Package/Methods.lean) and [source bindings](../core/Vive/Core/Methods.lean) share the [ordered method table](../core/Vive/Core/Methods/Rows.lean). The [source registry](../core/Vive/Core/Methods/Registry.lean) indexes exact tuples as each row grows, so the compiler can detect duplicate bindings without rescanning the row. The [selection rule](../core/Vive/Core/Instantiation/Selection.lean) decides which body a call uses. The [method index](../core/Vive/Core/Instantiation/MethodIndex.lean) shares that rule across open and concrete calls and proves that indexed lookup preserves the first matching name and tuple.

[Source.Instruction](../core/Vive/Source/Instruction.lean) holds the instruction forms and their word representations. [Source.Call](../core/Vive/Source/Call.lean) parses physical calls and preserves their operand boundaries for the body reader. A parser edit can leave the SSA builder and the package image codec up to date.

The Core driver uses [Coverage.Checks](../core/Vive/Compiler/Coverage/Checks.lean) for typing and wait queries on standalone files. [Coverage.Input](../core/Vive/Compiler/Coverage/Input.lean) retains the source catalog for proof reports. Import [Coverage.Load](../core/Vive/Compiler/Coverage/Load.lean) for `Coverage.loadFile` to read files and apply host grants. [Coverage.File](../core/Vive/Compiler/Coverage/File.lean) reads the full set of certificates in the separate [coverage executable](../core/CoverageMain.lean). Changing a source or C proof reader can leave all five daily tools up to date. Run `./dev coverage FILE NAME` to build the full reader and query a procedure. Run `./dev check formal` to rebuild and audit the Lean declarations.

Use [Workers.Code](../core/Vive/C/Callback/Workers/Code.lean) for a typed C callback graph and [Workers.Evaluate](../core/Vive/C/Callback/Workers/Evaluate.lean) to execute it. [C.Callback.Workers](../core/Vive/C/Callback/Workers.lean) reads and runs a named worker from supplied C definitions. The [atomic journal](../core/Vive/C/Sync/Scheduled/History.lean) and [joined-task protocol](../core/Vive/C/Sync/Joined/Protocol.lean) are independent of the hosted scheduler.

[Interleaving.Host](../core/Vive/Core/Reference/Interleaving/Host.lean) runs a task schedule with a provider driver. [Interleaving.Receipts](../core/Vive/Core/Reference/Interleaving/Receipts.lean) defines the obligation on that driver (`Hosted.Respondent`) and the evidence for a returned call (`Hosted.Receipt`). For shared cells, [Provider.Shared.Port](../core/Vive/Core/Reference/Provider/Shared/Port.lean) defines which transfers match a provider declaration. Given a scheduler receipt, [Provider.Shared.Schedule](../core/Vive/Core/Reference/Provider/Shared/Schedule.lean) proves that the host and the resumed worker observe the same transfer.

Lean 4.19 starts its own compiler even for JSON and language-server protocol imports. The [Lake options](../core/lakefile.toml) select runtime startup for `vive`, `nativeC`, `nativeOwn`, `packageCore`, `surfaceCompiler`, `declarations`, `viveEdit`, `viveLsp`, `viveCoverage` and the `referenceCases` test client. The [Python wheel](../python/backend.py) uses the same initializer. All imported modules still initialize. `viveCoverage` runs compiled certificate readers. Building and auditing their proofs still uses Lean's elaborator and kernel. Remove the executable's `moreLeancArgs` override if it starts using either at runtime.

A broad `import Std` also initializes time, networking and SAT support. Import the collections a module uses, such as `Std.Data.HashSet.Basic` for a set or `Std.Data.HashSet.Lemmas` for its membership laws. Lean supplies `Init` implicitly.

## Put a test where its failure can be diagnosed

Start with the smallest client that observes the behavior you changed. For a parser diagnostic, compare the location and message on one malformed source. For a lowering change, execute the emitted Core against an independently specified result. For an ABI change, call the generated worker from the affected host language and inspect the return status and caller-owned storage. For an application change, exercise the registered upstream callback or database operation with the same inputs on both builds.

Name the observation in the report. A retained-corpus check exercises its validator against the recorded data. A fresh run exercises the selected implementation. A theorem covers the assumptions and conclusions in its statement. A timing comparison needs a named workload and baseline. [Evidence storage](artifacts/README.md) · [Documentation standard](documentation.md)

## Test locations and entry points

Run the commands in this table from the checkout root. `./dev check calls source host` builds the combined prerequisites once and runs the independent clients concurrently. Choose any combination of Core and standard-library suites listed by `./dev check --help`. The [suite runner](../core/tests/run.py) lists the precise build targets and clients. Use `lake build CoreUnits` in `core/` for all compile-time unit assertions.

The `formal` and `tooling` suites share the [compiled program tests](../core/tests/integration/tooling/ProgramTests.lean). Run all four with `./dev check tooling --match ProgramTests.lean` or select a single source. For example, run `./dev check tooling --match NativeTransfers.lean` to replay descriptor transfers. From `core/`, run `lake exe surfacePrograms` for the [Surface program fixtures](../core/tests/integration/tooling/SurfacePrograms.lean) or add `correspondence`, `linking` or `transfers` to choose another client. Use `lake exe renderedIntegers` for the [integer statement reader](../core/tests/integration/integers/Rendered.lean). Lake checks declarations at build time. Each invocation runs the selected fixtures again.

For [byte storage](../core/std/tests/storage/check.py), [ordered loops](../core/tests/integration/ordered_loops.py), [affine loops](../core/tests/integration/loop_affine/rank.py) and [typed lanes](../core/tests/integration/typed_lanes/check.py), each Python client supplies its own expected outcomes and bytes. The [shared frame runner](../core/tests/integration/reference_cases.py) checks generated C and sends the same cases to [Reference](../core/tests/integration/ReferenceCases.lean). For example, `./dev check loops --test core/tests/integration/typed_lanes/check.py` builds and reuses the compiled `referenceCases` reader. A direct Python invocation builds and runs the same reader with `lake exe referenceCases`. The [B-tree clients](../core/bench/btree-bounds/check.py) group positional calls from one source file. Each call starts with fresh memory and accepts the same fuel and allocation options as `vive run`. A byte mismatch names the frame, view and first differing offset. The destination follows the read-only views. A negative offset in C points to a guard byte before the view.

[Differential](../core/tests/integration/differential/README.md), [integer ABI](../core/tests/integration/integers/README.md) and [object view](../core/tests/integration/object_views/README.md) tests use the same reader to replay positional calls. Reference admits a source once, prepares each named entry once and decodes signed results and mutable bytes through the [host-call interface](../core/Vive/Compiler/HostCall.lean). Each client compares those observations and native results with its own expectations.

[Place](../core/tests/integration/place_values/execution.py) and integer cases share a [scalar runner](../core/tests/integration/scalar_cases.py). It checks that C leaves the result untouched on refusal. Both the scalar and frame runners [compile the selected entries](../core/tests/integration/native_workers.py) together in a separate library for each batch. Run `./dev check calls --match place_values` for all place checks, or select `place_values/admission.py`, `place_values/execution.py` or `place_values/proofs.py` with `--match`. Only the proof client needs `viveCoverage`.

To narrow a run, pass one or more test paths after `--test` or filter the paths with `--match` and a substring or quoted glob. The runner builds only the selected checks’ prerequisites and supplies each client’s arguments. This example compares the C loop guards with Lean’s trip counts and span checks.

<!-- vive:run -->
```sh
./dev check loops --test core/tests/integration/ordered_loops/Guards.lean
```

| What changed | Command | What to inspect |
| --- | --- | --- |
| Focused Surface behavior | `./dev check surface --test component.test_byte_forwarding` | List unittest names or test files to share a build. Unit tests alone need only the frontend and Python's standard library. [Surface tests](../surface/TESTING.md) |
| Surface discovery or retained fixtures | `./dev check surface` | Full discovery includes unit, component and evidence suites and restores their retained inputs. Use `--match NAME` for a name pattern. |
| Surface output consumed by Core or Rust | `make test-surface-core` or `make test-surface-exports` | [Cross-layer runners](../surface/tests/cross_layer/) exercise fresh generated code. The callable export tests need rustc. |
| Core source, packages or editor | `./dev check source packages tooling` | [Source forms](../core/tests/integration/source_forms/README.md), [package clients](../core/tests/integration/packages/README.md) and [editor fixtures](../core/tests/integration/tooling/) exercise the selected consumer. |
| Linked calls and host storage | `./dev check calls host differential` | Check argument transfer, both exits and observable memory. The [differential suite](../core/tests/integration/differential/README.md) compares Reference and native executions. |
| Word SSA, byte bounds, loops or optimizer tooling | `./dev check words bounds loops optimizer` | [Lean units](../core/tests/unit/) check local transfer rules. Integration cases exercise the selected worker and its behavior. |
| Lean specification or compiler proof | `make proof` or `./dev check formal` | The first builds the specification, audits its axioms and checks the source examples. The second includes those checks, the [Core audit](../core/Audit.lean) and the correspondence fixtures. |
| Storage or collections | `./dev check stdlib` | [Library clients](../core/std/tests/) observe mutation, growth, refusal and cleanup. |
| Native or embedded build inputs | `./dev check build-inputs` or `make test-core-build-inputs` | Add `--match native_object_inputs` to the `./dev` command for [linker input tests](../core/tests/unit/native_object_inputs_check.py) without a build. `--match native_artifacts` checks [incremental native builds](../core/tests/integration/native_artifacts_check.py). `--match embedded_sources` [rebuilds the compiler in a temporary checkout](../core/tests/integration/embedded_sources.py). |
| Python distribution | Follow the [wheel guide](../python/README.md) | The [installed-wheel smoke test](../python/smoke.py) exercises the compiler and a native caller outside the source package. |
| Language specification | `make spec-conformance` | Follow the [paired workflow](spec/README.md) for generated editions, reviewed sources and executable fixtures. |
| Benchmark harness | `make test-bench-unit PYTHON=python3` or `make test-bench-integration PYTHON=python3` | Unit cases cover sampling and statistics. Integration cases use real builds and subprocesses. For workload verification see the [benchmark guide](../benchmarks/README.md). |
| Root research controls | `make test-root` or `make verify` | Choose Python regressions or native/Wasm arithmetic verification. |

The Python [Make targets](../Makefile) default to the interpreter created by `make setup`. Native clients need a C compiler, and some also need Rust or a configured upstream checkout. Check the owning guide before selecting a full application run.

## Following a byte read across the compiler

Consider a one-byte load at offset nine in the [Opus header parser](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/opus/packet.vive). It needs at least ten bytes. In this parser, a successful window operation and a check that its size equals 19 establish that the load fits. The [fact transfer](../core/Vive/Analysis/Difference.lean) tracks the guaranteed space between an offset and the end of a view. At a branch join it keeps the bound that holds on every incoming path. The [planner](../core/Vive/Core/Difference/Plan.lean) uses that bound to decide whether the load fits. If it cannot establish the extent, the generated worker checks the length and can refuse. The [soundness argument](../core/Vive/Core/Difference/Reference.lean) connects the planner's answer to the modeled operation.

For a transfer-rule change, start with the [difference unit](../core/tests/unit/Difference.lean). For a change to how native code uses the answer, run `./dev check bounds` and [inspect the Opus load](../core/tools/optimizer.md). For a change to packet handling, compare the registered FFmpeg callback against the stock build. Each check answers a different question about the same read.
