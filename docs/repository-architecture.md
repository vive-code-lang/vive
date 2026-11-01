# Repository architecture and test ownership

Vive has two language layers. Surface owns source meaning. Core admits procedures and owns their modeled execution. A new optimization, host binding or port should depend on the smallest public interface that provides the facts it needs. The [Vive 2.0 design](vive/20-vive-2-design.md) defines the intended language boundary. This guide describes where to put implementation and tests.

## Module map

The paths below locate the current implementations. The last column defines the interface to maintain as code moves. Core checks each declaration against its frame and host interface.

| Responsibility | Current home | Interface and dependency direction |
| --- | --- | --- |
| Agent commands | [Surface tools](../surface/tools/), [CLI](../surface/compiler/cli.py) and [native build driver](../surface/compiler/native_driver.py) | One command module per operation, such as inspecting context, applying an edit or exporting a group. Commands consume compiler diagnostics, declarations, revisions and source maps. Use the [Core query transport](../surface/compiler/core_interface.py) from the [core-api command](../surface/tools/core_api.py) to read a projection and the [declaration API](../surface/compiler/declarations.py) to select from it. Keep argument parsing and output formatting at the edge. |
| Surface syntax | [parser](../surface/compiler/parser.py), [source model](../surface/compiler/model.py) | Source text and a source name produce located tokens, declarations and syntax nodes. The parser owns precedence, syntax diagnostics and parsing limits. |
| Surface semantics | [checker](../surface/compiler/checking.py), [inference](../surface/compiler/inference.py), [module resolution](../surface/compiler/modules.py), [ownership](../surface/compiler/ownership.py) | Resolve names and local types, validate calls and account for duties on each exit. Hand a checked program to lowering. Agent tools use the compiler's answers for the same source. |
| Surface lowering | [Core emitter](../surface/compiler/lowering.py), [compiler entry points](../surface/compiler/frontend.py) | A checked program and an entry produce Core procedures and a source map. Emission stops at Core's public interface. Core independently checks the result. |
| Core frontend and admission | [module reader](../core/Vive/Source/Module.lean), [frontend](../core/Vive/Frontend.lean), [checker](../core/Vive/Values/Check.lean), [checked program](../core/Vive/Compiler/Program.lean) | Load each file once. Resolve each procedure to its named frame and bind calls to actual slots. Check data, loans, custody and protocol grants across both ordinary outcomes. |
| Reference execution | [host entry](../core/Vive/Compiler/Reference.lean), [activation and calls](../core/Vive/Values/Reference/Machine.lean), [scheduler](../core/Vive/Values/Reference/Scheduler.lean) | Run the checked graph with the supplied word, byte or protocol inputs. Closed services can report FIFO events and allocation receipts. |
| Optimization and lowering | [checked data passes](../core/Vive/Values/Optimize/), [word and owner facts](../core/Vive/Values/Native/WordFlow.lean), [frame lowering](../core/Vive/Values/Native/Lowering.lean) | Specialize the reachable graph for the entry. Each worker plan fixes slot types, argument passing, bank storage and transfers. A proof client can separately request a [scheduler certificate](../core/Vive/Compiler/Scheduler.lean). |
| Emitters and native build | [C entry](../core/Vive/Compiler/Native.lean), [C worker emitter](../core/Vive/Values/Native/WorkerBody.lean), [Rust entry](../core/RustHostMain.lean), [owning host entry](../core/HostOwnMain.lean) | The C worker emitter renders every checked procedure. The service and host wrappers supply their respective calling conventions. Clang or rustc compiles the generated source. |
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

## Test locations and entry points

Run these targets from the repository root. The Python suites use the environment from `make setup`. Surface evidence also uses `surface/authoring/requirements.txt` and its token encodings. Core integrations need the Lake toolchain pinned in `core/lean-toolchain` and a C compiler. The callable Surface gate also needs rustc.

| Owner and location | Command | What a pass establishes |
| --- | --- | --- |
| [Surface units](../surface/tests/unit/) | `make test-surface-unit` | The parser, declaration selector and individual independent models handle their own inputs. |
| [Surface components](../surface/tests/component/) | `make test-surface-component` | Real Surface components work together, including module loading, checking, lowering and tool commands. |
| [Surface retained evidence](../surface/tests/retained_evidence/) | `make test-surface-evidence` | Recorded results and frozen corpora satisfy their validators. |
| [Surface Python discovery](../surface/tests/) | `make test-surface-python` | Runs the three preceding scopes together. |
| [Surface cross-layer runners](../surface/tests/cross_layer/) | `make test-surface-core`, `make test-surface-exports` | Standalone scalar inputs reach Core admission, reference execution and native C. Callable exports also pass values and failures back to a Rust caller. Each target writes fresh artifacts outside the checkout. |
| [Core byte-read units](../core/tests/unit/FixedByteReads.lean) | `make test-core-byte-unit` | Transfer and join compute the expected bounds on small literal inputs. |
| [Core byte-read integration](../core/tests/integration/fixed_byte_reads.py) | `make test-core-byte-integration` | Reference execution and emitted C agree with independent expectations for literal and dynamic offsets, including refusal and destination canaries. |
| [Linked Core calls](../core/tests/integration/linked_calls.py) | `make test-core-linked-calls` | Check named and implicit calls, private by-value copies, reordered banks, FIFO workers and refusal. Compare reference and native results and invoke the word and copied-buffer ABIs. |
| [Standard-library collections](../core/std/tests/collections/check.py) | `make test-stdlib-collections` | Python lists, dictionaries and literal set expectations model the operations. The checked machine and native runtime exercise mutation, growth, refusal and cleanup. |
| [FFmpeg QOI suites](../ports/ffmpeg/tests/) | `make test-ffmpeg-unit`, `make test-ffmpeg-bindings`, `make test-ffmpeg-upstream` | Decode a literal packet in memory, exercise the exported Vive ABI, then run registered FFmpeg callbacks and FATE on matched stock and substituted builds. Pass nondefault build paths in `FFMPEG_TEST_ARGS="--stock-build ... --vive-build ..."`. |
| [DefraDB query suites](../ports/defradb/tests/) | `make test-defradb-unit`, `make test-defradb-bindings`, `make test-defradb-upstream` | Check query-policy decisions in memory, compare native frames against those decisions, then compare public cursor pages on matched servers. Set `DEFRA_ORIGINAL` and `DEFRA_CANDIDATE` to the two built CLI paths for the upstream target. |
| [Root prototype](../experiments/compiler.py), [paired specs](../docs/spec/README.md) | `make test-root`, `make verify`, `make spec-conformance` | Run root Python regressions, numeric native/Wasm verification and the paired spec's conformance fixtures respectively. |

The port targets above cover QOI and query policy. Other feature owners list their executable checks, pinned builds and matched inputs in the [FFmpeg guide](../ports/ffmpeg/README.md) and [DefraDB guide](../ports/defradb/README.md). Rust tests installed into the pinned DefraDB checkout live with its upstream suites. Feature-specific source corpora and their independent expectations stay together. Recorded measurements retain the paths and revisions that produced them.

## Following a byte read across the compiler

Core admission establishes operand types and which backing a procedure can read. The actual byte length can still depend on the caller. The [fact transfer](../core/Vive/Values/Optimize/FixedByteFacts.lean) tracks the minimum length known for a view and how much space remains after a known offset. At a join it keeps the weaker guarantee. An operation that invalidates the known length drops that fact. The [planner](../core/Vive/Values/FixedBytePlan.lean) solves those facts over an admitted procedure and answers whether a particular access fits. The [soundness argument](../core/Vive/Values/FixedByteBounds.lean) connects the answer to the modeled machine. When the planner cannot establish the extent, native execution keeps the ordinary bounds check.

This division gives each change a test home. A comparison-edge change belongs with the fact unit. A change in how an emitter consumes a proof belongs with the reference/native comparison. An FFmpeg packet that exercises that read through a registered callback belongs to the port. Timing the resulting codec stays with its benchmark and records the input, build and revision separately.
