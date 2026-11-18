# Repository architecture and test ownership

Vive has two language layers. Surface owns source meaning. Core admits procedures and owns their modeled execution. A new optimization, host binding or port should depend on the smallest public interface that provides the facts it needs. The [Vive 2.0 design](vive/20-vive-2-design.md) defines the intended language boundary. This guide maps the current implementation, its public boundaries, and the tests owned by each layer. The root `./vive` numeric frontend is an independent control; it is not the Surface-to-Core compiler.

## Module map

The paths below locate the current implementations. The last column defines the interface to maintain as code moves. Core checks each declaration against its frame and host interface.

| Responsibility | Current home | Interface and dependency direction |
| --- | --- | --- |
| Agent commands | [CLI](../core/Vive/Surface/Driver.lean), [checked authoring projections](../core/Vive/Surface/Authoring.lean), [host tools](../surface/tools/) | Read a checked context, propose edits or package an exported library. The compiled frontend returns the declarations, diagnostics and source locations. The host tools handle files, revisions and external build tools. |
| Surface syntax | [lexer, expressions and statements](../core/Vive/Surface/Syntax.lean), [module declarations](../core/Vive/Surface/Declarations.lean) | The parser attaches source locations to the same expressions and statements in a module, package member or framed body. |
| Surface semantics | [module frontend](../core/Vive/Surface/Frontend.lean), [resolver](../core/Vive/Surface/Resolve.lean), [elaborator](../core/Vive/Surface/Elaboration.lean), [typed checks](../core/Vive/Surface/Pipeline.lean) | Resolve each member against its imports and infer its local types. Module admission checks effects, tasks and ownership for the selected development profile. |
| Surface lowering | [procedure lowering](../core/Vive/Surface/Body.lean), [frame adaptation](../core/Vive/Surface/Framed.lean), [package source admission](../core/Vive/Surface/Package/Sources.lean), [export](../core/Vive/Surface/Export.lean) | Lower a typed procedure with its selected frame into located Core declarations. The file and package loaders hand these directly to Core. An explicit export also selects its reachable helpers and renders Core text and a source map. |
| Core frontend and admission | [module reader](../core/Vive/Source/Module.lean), [frontend](../core/Vive/Frontend.lean), [checker](../core/Vive/Core/Check.lean), [checked program](../core/Vive/Compiler/Load.lean) | Load each file once. Resolve each procedure to its named frame and bind calls to actual slots. Check data, loans, custody and protocol grants across both ordinary outcomes. |
| Core SSA | [SSA IR](../core/Vive/Core/SSA/IR.lean), [builder](../core/Vive/Core/SSA/Build.lean) | Name slot contents across control flow while preserving the identity of borrowed places. Inspect with `lake exe vive ssa FILE PROCEDURE` from `core/`. |
| Core packages | [package command](../core/Vive/Compiler/Package/Command.lean), [package design](../core/design/packages.md) | Check and link independently built libraries through `./vive package` from the repository root. Package admission and ABI are separate from Surface source admission. |
| Reference execution | [host entry](../core/Vive/Compiler/Reference.lean), [activation and calls](../core/Vive/Core/Reference/Machine.lean), [scheduler](../core/Vive/Core/Reference/Scheduler.lean) | Run the checked graph with the supplied word, byte or protocol inputs. Closed services can report FIFO events and allocation receipts. |
| Optimization and lowering | [checked-IR pipeline](../core/Vive/Core/Optimize/Pipeline.lean), [slot effects](../core/Vive/Core/Optimize/Effects.lean), [frame lowering](../core/Vive/Core/Native/Lowering.lean) | Optimize the concrete procedures reachable from the entry. Each procedure carries its bounds decisions and loop plans into lowering. C lowering assigns argument and bank storage. The modeled scheduler has its own [proof certificate](../core/Vive/Compiler/Scheduler.lean). |
| Native backend and host bindings | [Native export guide](../core/tools/native.md), [backend entry](../core/Vive/Compiler/Native.lean), [C workers](../core/Vive/Core/Native/WorkerBody.lean), [Rust bindings](../core/Vive/Core/Native/BorrowedABI.lean) | Native C implements the checked graph. Rust interfaces lend host storage and decode the worker’s ordinary exits. |
| Standard library, protocols and host support | [Vive libraries](../core/std/), [protocol adapters](../core/Vive/Std/), [native runtime](../core/runtime/) | A library algorithm is a checked Vive procedure. A primitive protocol supplies operation rules and a native adapter. The runtime owns target-specific backing, allocation and OS interactions. Library clients depend on the procedure or protocol interface. |
| Applications | [FFmpeg](../ports/ffmpeg/), [DefraDB](../ports/defradb/) | Each port owns its Vive routines, host bindings, upstream build and comparison fixtures. Put a generally useful algorithm in the standard library once it has a caller-independent contract. |
| Performance measurement | [Benchmark module](../benchmarks/), [microbenchmark policy](../benchmarks/POLICY.md), [historical inventory](../benchmarks/README.md#historical-performance-evidence) | Native cases compare the same input and observable results across Vive, Clang C++ and Rust. Bounded studies measure compiler work, allocation, instructions, artifact size and complete application operations. |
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

## Iterate on the compiler

After editing Lean, use `./dev build --changed` from the repository root.
It selects modified, staged and new modules in `core/Vive/` and
`core/tests/unit/`. Lake builds those modules and their imports, so you get
diagnostics before rebuilding downstream tools. Select a module explicitly
with `./dev build core/Vive/Core/SSA/Build.lean`. Both forms populate the
same Lake cache used by subsequent builds.

For a runnable compiler, name the tool you want, such as
`./dev build nativeC` or `./dev build surfaceCompiler`. You can name several
targets together. `./dev build` requests all five development tools.
`./dev check` with the relevant layers already builds its prerequisites.
Use that command directly when you are ready to exercise a change through
its clients. Changes to shared declarations need a downstream build to
catch errors in their consumers.

When adding a module, import the representation your code reads. For example,
`Vive.Core.IR.Program` defines a checked procedure and `Vive.Core.SSA.Build`
constructs one. `Vive.Source.Instruction` defines symbolic calls and
`Vive.Source.Call` parses them. `Vive.Surface.Syntax.Declarations` defines
declaration data and `Vive.Surface.Declarations` parses a module.
Keeping these dependencies explicit lets a parser or SSA edit reuse the
compiled analyses that only inspect the result.

To investigate a slow edit, run
`python3 benchmarks/studies/core/lean_rebuild.py REV --cases call ssa`
with the pinned Lake on `PATH`. The study makes a disposable copy with
`git archive`, builds the tools, then applies the selected edits in order.
It reports when Lake finishes the edited module, when all five tools are
current, and how many targets, object files and executables rebuilt.
[Rebuild study](../benchmarks/studies/core/lean_rebuild.py)

## Test locations and entry points

Run these targets from the repository root. The Python suites use the environment from `make setup`. Surface tests run the compiled Lean frontend. Surface evidence also uses `surface/authoring/requirements.txt` and its token encodings. Core integrations need the Lake toolchain pinned in `core/lean-toolchain` and a C compiler. The callable Surface gate also needs rustc.

During development, select the layers your edit touches. For example,
`./dev check calls source host` builds their combined prerequisites once and
runs their clients concurrently. You can include `bounds`, `loops`, `words`
and `stdlib` in the same command. Each client reports its exit code and elapsed
time. Pure Lean assertions use Lake's dependency tracking. Run all of those
assertions with `lake build CoreUnits` in `core/`. Integration clients run
fresh on every invocation. [Core suites](../core/tests/run.py)

For a Surface edit, `./dev check surface --test component.test_byte_forwarding`
runs one module, and `--match` selects test names across modules. Run
`./dev check surface` on the integrated revision. Full discovery schedules
whole modules on worker processes, including custom `load_tests` suites and
retained evidence. The runner uses POSIX fork to inherit the discovered cases.
[Surface runner](../scripts/surface_tests.py)

| Owner and location | Command | What a pass establishes |
| --- | --- | --- |
| [Surface units](../surface/tests/unit/) | `make test-surface-unit` | The parser, declaration selector and individual independent models handle their own inputs. |
| [Surface components](../surface/tests/component/) | `make test-surface-component` | Real Surface components work together, including module loading, checking, lowering and tool commands. |
| [Surface retained evidence](../surface/tests/retained_evidence/) | `make test-surface-evidence` | Recorded results and frozen corpora satisfy their validators. |
| [Full Surface discovery](../surface/tests/) | `./dev check surface` or `make test-surface` | Runs the three preceding scopes together. |
| [Surface cross-layer runners](../surface/tests/cross_layer/) | `make test-surface-core`, `make test-surface-exports` | Standalone scalar inputs reach Core admission, reference execution and native C. Callable exports also pass values and failures back to a Rust caller. Each target writes fresh artifacts outside the checkout. |
| [Embedded Core sources](../core/tests/integration/embedded_sources.py) | `make test-core-build-inputs` | Build an isolated exporter, edit an embedded library and observe the warm export. |
| [Core word SSA](../core/tests/unit/WordSSA.lean) | `make test-core-word-unit` | Joined words preserve both incoming values after source overwrites. Cyclic loop arguments transfer simultaneously. |
| [Core byte-read units](../core/tests/unit/Difference.lean) | `make test-core-byte-unit` | Difference transfers preserve a cursor bound when unsigned subtraction is exact. |
| [Fixed byte reads](../core/tests/integration/fixed_byte_reads.py) and [named byte fields](../core/tests/integration/named_byte_fields.py) | `make test-core-byte-integration` | Reference execution and emitted C agree on literal and dynamic offsets, refusal, partial writes and canaries. Rust callers exercise the same checked decisions across calls. Named fields resolve to the same checked instructions as literal offsets. |
| [Linked Core calls](../core/tests/integration/linked_calls.py) | `make test-core-linked-calls` | Check named and implicit calls, private by-value copies, reordered banks, FIFO workers and refusal. Compare reference and native results and invoke the word and copied-buffer ABIs. |
| [Core source forms](../core/tests/integration/source_forms/README.md) | `make test-core-source-forms` | Compare additive exits, refusal propagation, word literals and bit operations through the checked reference and native code through C and Rust callers. |
| [Core host views](../core/tests/integration/host_views.py) | `make test-core-host-integration` | Run the same borrowed inputs through reference execution, native C, direct Rust and Rust calling the generated C ABI. Check guarded and dynamic reads, scalar calls, owned storage and refusal outputs. |
| [Standard-library collections](../core/std/tests/collections/check.py) | `make test-stdlib-collections` | Python lists, dictionaries and literal set expectations model the operations. The checked machine and native runtime exercise mutation, growth, refusal and cleanup. |
| [FFmpeg QOI suites](../ports/ffmpeg/tests/) | `make test-ffmpeg-unit`, `make test-ffmpeg-bindings`, `make test-ffmpeg-upstream` | Decode a literal packet in memory, exercise the exported Vive ABI, then run registered FFmpeg callbacks and FATE on matched stock and substituted builds. Pass nondefault build paths in `FFMPEG_TEST_ARGS="--stock-build ... --vive-build ..."`. |
| [DefraDB query suites](../ports/defradb/tests/) | `make test-defradb-unit`, `make test-defradb-bindings`, `make test-defradb-upstream` | Check query-policy decisions in memory, compare native frames against those decisions, then compare public cursor pages on matched servers. Set `DEFRA_ORIGINAL` and `DEFRA_CANDIDATE` to the two built CLI paths for the upstream target. |
| [Root prototype](../experiments/compiler.py), [paired specs](../docs/spec/README.md) | `make test-root`, `make verify`, `make spec-conformance` | Run root Python regressions, numeric native/Wasm verification and the paired spec's conformance fixtures respectively. |
| [Benchmark units](../benchmarks/tests/unit/) | `make test-bench-unit PYTHON=python3` | Case selectors, paired sampling, statistics and study accounting work on small fixtures. |
| [Benchmark integration](../benchmarks/tests/integration/) | `make test-bench-integration PYTHON=python3` | Real compiler, Git worktree and subprocess checks cover native calls, source reissue, launch isolation and process accounting. `make test-bench` runs both scopes. |
| [Native benchmark qualification](../benchmarks/README.md#check-and-diagnose) | `./benchmarks/bench check compact-mixed` | The selected Vive procedure and independent Clang C++ and Rust controls pass the case's output and refusal checks and agree on the one-call witness. |

The port targets above cover QOI and query policy. Other feature owners list their executable checks, pinned builds and matched inputs in the [FFmpeg guide](../ports/ffmpeg/README.md) and [DefraDB guide](../ports/defradb/README.md). Rust tests installed into the pinned DefraDB checkout live with its upstream suites. Feature-specific source corpora and their independent expectations stay together. Recorded measurements retain the paths and revisions that produced them.

## Following a byte read across the compiler

Core admission establishes operand types and which backing a procedure can read. The actual byte length can still depend on the caller. The [fact transfer](../core/Vive/Analysis/Difference.lean) tracks the minimum length known for a view and how much space remains after a known offset. At a join it keeps the weaker guarantee. An operation that invalidates the known length drops that fact. The [planner](../core/Vive/Core/Difference/Plan.lean) solves those facts over an admitted procedure and answers whether a particular access fits. The [soundness argument](../core/Vive/Core/Difference/Reference.lean) connects the answer to the modeled machine. When the planner cannot establish the extent, native execution keeps the ordinary bounds check.

This division gives each change a test home. A comparison-edge change belongs with the fact unit. A change in how an emitter consumes a proof belongs with the reference/native comparison. An FFmpeg packet that exercises that read through a registered callback belongs to the port. Timing the resulting codec stays with its benchmark and records the input, build and revision separately.
