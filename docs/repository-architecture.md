# Repository architecture and test ownership

Vive has two language layers. Surface owns source meaning. Core admits procedures and owns their modeled execution. A new optimization, host binding or port should depend on the smallest public interface that provides the facts it needs. The [Vive 2.0 design](vive/20-vive-2-design.md) defines the intended language boundary. This guide describes where to put implementation and tests.

## Module map

The paths below locate the current implementations. The last column defines the interface to maintain as code moves. System, typed Values and the host profiles have different admission rules.

| Responsibility | Current home | Interface and dependency direction |
| --- | --- | --- |
| Agent commands | [Surface tools](../surface/tools/), [CLI](../surface/compiler/cli.py) | One command module per operation, such as inspecting context, applying an edit or exporting a group. Commands consume compiler diagnostics, declarations, revisions and source maps. Use the [Core query transport](../surface/compiler/core_interface.py) to read a projection and the [declaration API](../surface/compiler/declarations.py) to select from it. Keep argument parsing and output formatting at the edge. |
| Surface syntax | [parser](../surface/compiler/parser.py), [source model](../surface/compiler/model.py) | Source text and a source name produce located tokens, declarations and syntax nodes. The parser owns precedence, syntax diagnostics and parsing limits. |
| Surface semantics | [checker](../surface/compiler/checking.py), [inference](../surface/compiler/inference.py), [module resolution](../surface/compiler/modules.py), [ownership](../surface/compiler/ownership.py) | Resolve names and local types, validate calls and account for duties on each exit. Hand a checked program to lowering. Agent tools use the compiler's answers for the same source. |
| Surface lowering | [Core emitter](../surface/compiler/lowering.py), [compiler entry points](../surface/compiler/frontend.py) | A checked program and an entry produce Core procedures and a source map. Emission stops at Core's public interface. Core independently checks the result. |
| Core frontend and admission | [System entry](../core/Vive/LowLevel.lean), [Values IR](../core/Vive/Values/IR.lean), [Values checker](../core/Vive/Values/Check.lean) | Parse and resolve Core procedures, then check the graph for the selected profile. Ownership answers who must consume or transfer a resource. Access answers which backing a caller may read or write, and for how long. Calls and both returns must satisfy both. |
| Reference execution | [System execution](../core/Vive/Executable.lean), [Values reference](../core/Vive/Values/Reference/), [Values runner](../core/Vive/Values/Run.lean) | Execute admitted operations and expose their observable outcomes. Keep this route usable without the native optimizer so a differential test has an independent comparison. |
| Optimization and lowering | [System passes](../core/Vive/Optimize/), [Values passes](../core/Vive/Values/Optimize/) | A pass consumes a specified graph or operation family and returns a rewrite or a fact for a later stage. Put reusable range, access and call facts here. Keep target layout and instruction selection with the target that needs them. |
| Emitters and native build | [C entry](../core/NativeMain.lean), [Rust entry](../core/RustHostMain.lean), [owning-host experiment](../core/HostOwnMain.lean) | Emit C source and callable declarations, or Rust for an admitted host profile. Build drivers invoke Clang, GCC or rustc. Flags, linking and process execution belong to those drivers. |
| Standard library, protocols and host support | [Vive libraries](../core/std/), [protocol adapters](../core/Vive/Std/), [native runtime](../core/runtime/) | A library algorithm is a checked Vive procedure. A primitive protocol supplies operation rules and a native adapter. The runtime owns target-specific backing, allocation and OS interactions. Library clients depend on the procedure or protocol interface. |
| Applications | [FFmpeg](../ports/ffmpeg/), [DefraDB](../ports/defradb/) | Each port owns its Vive routines, host bindings, upstream build and comparison fixtures. Put a generally useful algorithm in the standard library once it has a caller-independent contract. |
| Research controls and proofs | [numeric prototype](../experiments/compiler.py), [independent Lean project](../proofs/lean/), [Core audit](../core/Audit.lean) | The root numeric frontend has its own native and Wasm route. Lean is the implementation and proof language for Core. Keep an operation's preservation argument with its model or pass, and keep the separately pinned proof project independently buildable. |

For example, a fixed-width byte read belongs to the storage interface. A pass can use a dominating length test to discharge its bounds check. The emitter uses that fact to select a load. An FFmpeg header parser calls the operation and supplies the input. Codec-specific knowledge stays in FFmpeg, and an unproved read retains its ordinary refusal path. [Fixed-offset bounds](../core/bench/optimizer/fixed-byte-bounds/README.md)

## Put a test where its failure can be diagnosed

| Kind | Scope and inputs | Example |
| --- | --- | --- |
| Unit | One component, a small in-memory input and an expected result. Run without a compiler build, subprocess, application checkout or saved campaign report. | Parse a malformed literal and inspect its source location. Evaluate a range transfer function at its boundary. |
| Component integration | Two or more modules of one layer through their real interfaces. Name both ends of the behavior. | Parse a scalar procedure, infer its domain and inspect the emitted Core. This verifies Surface's pipeline even when it takes milliseconds. |
| Cross-layer integration | Execute a named producer and consumer. Use an independent expected outcome. A missing compiler or host prerequisite must fail the run. | Feed Surface output into Core, run the reference, compile the generated C and execute it. Test a Rust caller separately when the callable ABI is the subject. |
| Evidence validation | Read a retained report or corpus and detect missing, corrupt or inconsistent observations. | Change a recorded refusal into a success and require the validator to reject it. A pass establishes the validator's behavior on that record. |
| Application integration | Build the relevant host and compare externally observable behavior on the same fixtures. | Run a registered FFmpeg decoder against stock FFmpeg. Compare DefraDB query results before and after reopening a store. |
| Proof or performance | Check a theorem with its pinned toolchain, or measure a named workload against a named baseline. | Audit an ownership invariant. Measure a generated loop after checking its outputs and emitted guards. |

A port can have all three executable scopes. A pure packet-oracle test is a port unit. Comparing the port's Vive routine with the oracle through Core is an integration test. Running the routine inside an upstream decoder is an application test. The same distinction applies to a DefraDB policy function and its transaction or HTTP behavior.

## Target test layout

Use these homes for new work. Move an existing suite when its live callers and fixture paths can move together.

```text
surface/tests/unit/                  parser, inference rules, individual tools and oracles
surface/tests/component/             Surface module loader, checker, lowering and command integration
surface/tests/                       existing Surface-to-Core runners, evidence and feature corpora
core/tests/unit/                     checker rules, reference primitives and individual pass decisions
core/tests/integration/              admission to reference, or a named pass through one emitter
core/std/tests/<library>/            library model and scoped reference/native comparison
ports/<app>/tests/unit/              isolated port logic and independent expected results
ports/<app>/tests/bindings/          Vive entry called through the application's host interface
ports/<app>/tests/upstream/          original versus ported application on matched inputs
```

The Core and port directories in this tree are migration destinations. Today their executable checks largely live under `core/bench/` and beside individual port features. Keep a cross-layer suite with the producer or application that owns its end-to-end claim. For a new Surface-to-native profile, give it a named runner under `surface/tests/cross_layer/`; the existing scalar and export entry points already have users. Keep benchmark timing separate even when it uses the same fixtures.

## Run by scope

Run from a full developer checkout. The Python suites use the project environment from `make setup`. The evidence and broad Surface suites also use `.venv/bin/python -m pip install -r surface/authoring/requirements.txt` and the token encodings used by those fixtures.

| Command | What executes |
| --- | --- |
| `make test-surface-unit` | Tests in `surface/tests/unit/`, currently parsing, declaration selection and independent scalar/outcome oracles. |
| `make test-surface-component` | Tests in `surface/tests/component/`, currently the scalar and outcome frontend pipelines. |
| `make test-surface-evidence` | The explicitly named `test_*_evidence.py` validators. Additional historical validators remain in the broad suite. |
| `make test-surface-python` | All Python-discovered Surface regressions, including legacy mixed tests. |
| `make test-root` / `make verify` | Root prototype and operation-model Python tests / the separate numeric native and Wasm verification runner. |
| `make test-surface-core` | The standalone scalar corpus through actual Core admission, reference execution and native C. |
| `make test-surface-exports` | Callable scalar exports through Core, C and a Rust caller. |
| `make spec-conformance` | The paired spec check and its declared Core conformance fixtures. |
| `cd core && python3 bench/optimizer/bounds/check.py` | The optimizer's bounds cases, independent outcomes and emitted guard counts. |
| `cd core && python3 bench/collections/check.py` | Selected standard-library collections through the native harness. |

The native gates require the pinned Core Lake toolchain on `PATH` and a system C compiler. Callable exports also require rustc. Each Surface native target prints its fresh report or artifact directory. Port owners maintain the exact checkout, build and test commands in the [FFmpeg guide](../ports/ffmpeg/README.md#check-the-port) and [DefraDB guide](../ports/defradb/README.md#run).

## Migration order

1. **Surface and agent tools.** The scalar parser, checker and lowering modules now have separate implementation homes. Existing tools can call the public frontend API. Put new parser tests in `unit/` and source-through-emission tests in `component/`. When touching an older mixed file, split by the code it executes. Declaration selection now has a pure metadata API shared by the query and inspection paths. Move the remaining CLI dispatch into the command that owns each behavior as those commands change.
2. **Core and native targets.** Migrate one operation family with its caller, reference semantics, optimization facts and target tests. Start with bounds facts for checked byte reads. Record which facts admission guarantees and which ones an optional optimization establishes. Keep the existing System and Values entry points and audit the relevant proof imports when moving Lean modules.
3. **Standard library.** Group tests by library API, such as byte spans, vectors or ordered maps. Keep a small independent model beside the library test. Give reference/native agreement its own integration command. Preserve the benchmark driver, input sizes and historical measurements under their original revisions.
4. **Ports.** Work one vertical slice at a time. For FFmpeg, start with a codec that already has an isolated leaf check and a registered callback test. For DefraDB, start with a query-policy routine and its host test. Separate routine, binding and upstream tests before relocating source, patches or pinned fixtures.
5. **Shared suites and history.** Keep broad discovery available while migrating. Move a fixture with its consumers and update live report producers in the same change. Retained reports continue to describe the revision that produced them. A targeted run should have an owner, an entry point and a stated scope before the old route is retired.
