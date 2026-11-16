# Surface behavior and integration tests

Choose tests by the behavior changed. Start with the affected compiler or tool suite, then use real Core/reference/native integration when lowering or ABI behavior changes. A retained report is historical evidence, not a new test run.

From the repository root, run the Surface suite with the compiled Lean frontend, the Python test harness, the pinned tokenizer, restored research receipts and canonical temporary paths:

```sh
./dev check surface
```

For direct test invocations, keep the system C compiler first on PATH. Use an
absolute Lake path or append its toolchain directory: prepending it can select
Lean's bundled Clang without the system C header setup needed by host fixtures.

To run a known module, class, or method, use its dotted unittest name. This runs only that target in the current Python environment. If the target reads retained evidence, restore its documented group first.

```sh
./dev check surface --test component.test_module_edits.ModuleEdits.test_private_dependency_change_refuses_even_with_unchanged_api
```

To find tests by a name pattern, `./dev check surface --match NAME` filters discovery in the prepared environment. The underlying Make targets run unit, component, and retained-evidence suites separately with your selected Python. Component and retained-evidence targets restore their inputs automatically. For direct Python discovery, run `python3 scripts/artifacts.py restore research` first. Shared provider data and source transformations live in `tests/fixtures/`. [Test map](../docs/repository-architecture.md#test-locations-and-entry-points) · [Evidence storage](../docs/artifacts/README.md)

Independent behavior and the complete Surface → Core → native-output path are release gates for every implemented subset. A parser pass, a checked handwritten Core program, or agreement between two backends is insufficient alone. See the [implementation plan](PLAN.md) and [durable checkpoint](PROGRESS.json) for what has actually run.

The first scalar gate is executable: `python3 -m unittest discover -s surface/tests -p 'test_*.py' -v` checks source/oracle contracts; `python3 surface/tests/cross_layer/integration.py --report /tmp/vive-surface-tests.json` runs real Core/native integration with the pinned Lake on `PATH` (or `--lake /path/to/lake`). The [committed report](../docs/spec/results/surface-scalar.json) records 391 input cases, both native optimization profiles, independent expected results, public CLI checks and edit/mutation controls. The remaining resource/concurrency sections below are planned coverage, not an implemented claim.

The callable gate is `python3 surface/tests/cross_layer/exports.py --artifacts /tmp/vive-surface-exports`. It emits direct-word Core entries, checks independent outcomes through the Core reference executor and calls the emitted C from Rust with runtime inputs. The [export report](../docs/spec/results/surface-exports.json) covers the scalar corpus plus zero-argument success and trap cases with Clang and GCC. Trap cases must preserve the caller's result sentinel. The hand-authored Rust test caller is not a generated product wrapper.

For a single byte-library change, `python3 surface/tests/stdlib/be/check.py`
runs the frozen big-endian field and AIFF cases through both Surface call
modes, Core Reference and native O0/O3. It uses the current checkout and
writes its build products to a temporary directory. Pass `--lake` and `--cc`
to select the toolchain. [Byte replay](tests/stdlib/be/README.md)

Time a cold CLI invocation separately from repeated requests to an already running `surfaceCompiler serve` process. For a package, measure the clean build, a no-op rebuild and a rebuild after a helper edit. Run the emitted native program separately to measure its execution time. The earlier DefraDB study measured Python process startup and environment imports in the compiler at its recorded revision. [M5 and Xeon measurement recipe](../benchmarks/studies/core/surface_frontend_cutover/README.md) · [Historical CLI timing](../benchmarks/results/2026-11-13-surface-cli-startup/README.md)

## Reference tapes

For repeated host calls, use Core's `prepareHostEntry` once per distinct
procedure in a loaded program. Call `prepared.runObserved` for each case. The
prepared value holds checked code and its public input/output schema. Each
call still binds that row's inputs, initializes its external memory and uses
its own fuel and allocation policy. Keep any cache local to the loaded program.
The [Words observer](tests/libraries/word-spans/SpanReference.lean) handles any
span parameter position, mixed procedures and optional fault-site output.

On M5, counterordered complete Lean invocations for the original 16-case
Words search tape took 2.96 seconds with per-row preparation and 0.98 seconds
with reuse. The original 36 host-ordering cases took 0.88 and 0.61 seconds.
Small scalar controls were dominated by startup, and the short interleaved
span control took 0.62 and 0.73 seconds. Twelve old/new tapes returned
byte-identical results for 256 rows, including fault anchors. These are
Reference test times. The [AV1 tape comparison](tests/algorithms/av1-sized-header/README.md#reference-receiver-cost)
and [saved batch observations](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-reference-batches-20261113.tar.gz)
give the conditions and samples.


## Independent expectations

Write expectations from the language contract before implementing its lowering. Small literal input/output tables cover boundaries; mathematical oracles use arbitrary-precision host integers and explicit domain checks rather than the compiler's expression evaluator, inference, guards or code generator. Reference formulas must use a different algorithm where practical: the triangular-number formula checks a source loop, for example.

The oracle must not import Surface compiler modules, parse emitted Core to derive expected answers, update itself from actual output, or copy generated code. Keep known-answer cases alongside randomized/finite-domain checks so an erroneous oracle has an independent control. Record oracle provenance and seed. Differential agreement is additional evidence, never the sole definition of correctness.

## Test layers

| Layer | Required evidence | Typical defects caught |
| --- | --- | --- |
| Source diagnostics | Exact diagnostic class and original source span for invalid/unsupported programs | Wrong domain, unresolved inference, unbound names, duplicate declarations, unsupported features masquerading as accepted code |
| Independent behavior | Reviewed literal cases and separate mathematical/state-machine oracles | Wrong arithmetic, failure timing, result mapping or recovery outcome |
| Core admission | Feed the actual generated file to the pinned public Core checker and executable admission | Invalid slots/branches, missing exits, inappropriate host entry |
| Core execution | Run that exact generated program through the reference machine | Incorrect evaluation order, branch/loop/call lowering and runtime guards |
| Native integration | Emit C from that same checked Core, compile/link its required components, launch the executable or caller and inspect final output/status | Renderer, compiler, runtime, ABI and process-boundary errors |
| Driver/host integration | When admitted, exercise real local files, sockets, ownership transfers, host projections and failure injection | Cleanup order, leaked owners, stale borrows, adapter assumptions and unknown external outcomes |

Every applicable execution path must independently match the expected outcome. Native and interpreter agreement on a wrong answer fails. Check typed/runtime failure separately from compiler failure, invalid host input, signal/crash, timeout or malformed output. Never turn an infrastructure failure into an expected language rejection.

## First scalar corpus

Cover the bounded sum example and additional independently authored programs. Required families are zero/boundary/out-of-domain inputs; arithmetic and intermediate overflow; subtraction underflow; narrowing; nominal cross-domain rejection; left-to-right evaluation; comparison boundaries; branches and loops; local inference; acyclic calls; boolean short-circuiting; lexical shadowing; and source edits that change behavior. Explicitly reject unsupported signed/exact/floating domains, recursive calls or wider operations in the first declared profile.

Use exhaustive inputs for small domains and fixed-seed samples for larger domains. Include cases where a mathematically equivalent rewrite would incorrectly remove an intermediate trap. Add one failing guard at a time and verify that an unexecuted branch does not trap. Constant-invalid code must reject before emission; dynamic invalid values must fail at runtime under the profile's trap policy.

The initial profile may admit only nonnegative domains with maximum bounds of `2^32 - 1`. This keeps multiplication of admitted operands within Core's unsigned 64-bit transport before the result guard; it is an implementation limit, not a new source type or a production numeric decision. Larger operation constants and unsupported bounds must reject explicitly. Host input checks still cover the full unsigned transport range. Review this restriction in the paired specs when the profile becomes executable.

## Full-flow execution contract

For each standalone positive or dynamic-failure fixture, start from its Surface source and input, invoke the real Surface compiler, retain generated Core and source mappings, invoke Core `check-exe`, execute the Core reference, invoke `nativeC`, compile/link C with the actual runtime, and execute the artifact. Compare final values, failure status and required observable effects with the independent expectation. No precompiled artifact, handwritten lowering, mocked Core checker or expected-output shortcut may substitute for a stage.

For callable scalar entries, use `emit-core-export` and Core's public `nativeC export` admission. Pass the same runtime inputs to the Core reference executor and a native caller, including zero-argument entries. Retain generated Core, maps, C, objects, caller and case data. The pure-word path needs runtime headers but no `runtime.c`; callers must provide valid aligned writable result storage. Test success values and false/unchanged-result traps separately, including successful Bool false.

Use fresh temporary outputs so a failed build cannot run a stale executable. Record the tested Git revision, source paths, commands, toolchain versions, native flags, seeds, elapsed times and artifact sizes. Pass `--artifacts PATH` with a new directory to retain generated Core, source maps, C and native witnesses outside tracked source. Reports distinguish planned, passed, failed, unsupported and unavailable. Missing required tools or a missing Surface compiler makes the required integration gate fail; it never yields a green skipped suite.

Exercise at least development and optimized native builds. Retain output/result observation support in both during correctness testing; measure stripped deployment artifacts separately. Source edits must demonstrably change generated code and behavior; cosmetic edits should preserve behavior. Run Core native tools through public interfaces and preserve their proof/trust boundaries.

## Expanding resource and concurrency coverage

Each admitted RP family needs acquisition success/refusal, use, transfer, finalization, early return, failure, cancellation where relevant, and misuse rejection. Preserve SSH together with files, transactions, sockets, cursors, locks, tasks and device/foreign resources. Inject partial initialization, cleanup failure, duplicate release, wrong-instance settlement and unknown remote completion. A simulated driver establishes its model contract only; real adapter tests remain separate.

For scoped concurrency, cover disjoint/overlapping access, escaped observations, dropped linear results, spawn refusal, cancellation request versus quiescence, and bounded schedule exploration with replayable seeds. A timeout is not evidence of deadlock freedom. Known Core phase/instance gaps remain explicit blockers for the affected profiles, not expected failures that make broad lifecycle claims pass.

For the planned async-operation slice, freeze the eight
[Nuclei-derived control families](../docs/research/async-operation-contracts.md#independent-tests-before-implementation)
before lowering: pre/post-submission cancellation, event identity/order, task
termination with outstanding I/O, abandoned-read data, partial writes, capacity
exhaustion, descriptor reuse and unresolved shutdown. Require positive schedule
witnesses and deliberately broken implementations that the oracle catches.
Keep buffer-access release separate from identity retirement, and model each
backend's actual receipts. Model evidence does not substitute for the full
Surface → admitted Core → native adapter path. The old equal-field phase bypass
is historical; current Core rejects that frame declaration and supports distinct
opaque resource phases. Remaining source/adapter gaps must be identified precisely.

## Regression strength and CI

Check that the corpus detects deliberate faults such as changing `<` to `<=`, dropping a domain guard, reordering a trapping expression, returning a constant, or accepting a stale/invalid source edit. Make these mutations in isolated temporary artifacts; never alter the shared Core checkout. Recompute native output after mutation and require a behavioral mismatch or admission failure. Retain minimized counterexamples for real defects.

Run fast source/oracle checks on every relevant change. The required scalar integration job must build the pinned Core tools and run both standalone and callable gates before publishing those profiles as supported. Longer seeded, driver and sanitizer checks can be separate explicit jobs as their capabilities exist. Publish per-profile results; a green scalar job cannot stand for resource, concurrency, Wasm, richer host-export or DefraDB parity.

Schema/specification checks continue separately. Before changing an expected result, resolve the language contract explicitly and review the affected VC/SF rule; do not bless an implementation regression by refreshing snapshots. Keep the two language references and implementation status in parity.

The experimental [checked editor](EDITING.md) has independent stale/invalid/concurrent/interrupted-write controls and a separate before/after Surface-to-Core/native replay. Run `python3 surface/tests/edit_integration.py --artifacts /tmp/surface-edits --report /tmp/surface-edits.json` after editor or related lowering changes. Missing tools fail; semantic validation alone is not a native integration result.

The [synchronous resource controls](tests/resources/README.md) now provide the first independent S1 lifecycle corpus: partial acquisition, LIFO cleanup, consumed close errors and retained close refusal. These controls remain hand-authored Core/native evidence; the separate opaque-owner gate below exercises generated Surface lowering.

The [tagged-outcome control](tests/outcomes/README.md) checks the prerequisite boundary for returned `Result` alternatives: named tag/payload outputs, private failure without publication, and an independently detected wrong-tag mutation. It is hand-authored Core evidence, not Surface Result implementation.

The [result corpora](tests/results/README.md) separately test generated Surface `Result[A,B]` returns. Run `replay.py` with Core’s pinned Lake and a C compiler: the default constructor suite has 131 independent inputs, `--suite forwarded` has 167 for direct helper forwarding, and `--suite matched` has 225 for exhaustive direct-call matching plus 16 standalone scalar cases. `--suite locals` adds 225 independently frozen composition inputs, 16 standalone cases and copy/snapshot/zero-error mutation controls. Both callable strategies must pass reference/O0/O2/sanitized, plus wrong-tag and source-edit controls; standalone matching must pass reference/O0/O2. The [propagation corpus](tests/propagation/README.md) adds 337 exact-error `?` cases under both strategies and 24 standalone clients, with independent order/trap/error-zero expectations. General resource cleanup remains pending.

The [combined cleanup control](tests/resources/README.md#operation-and-cleanup-errors) runs the eight frozen operation/finalizer cases through a checked Core provider model and native builds. It must preserve both error payloads, ordinary error value zero, modeled event order and one finalization. It also rejects abandonment/retry and detects admitted payload/count mutations. Keep this hand-authored control separate from the actual-file resource replay and the separately recorded generated Surface cleanup.

The [checked-library corpus](tests/libraries/README.md) covers 176 independently
frozen inputs under inline/shared lowering, actual Core admission, reference and
native O0/O2/sanitizer profiles. It checks named argument placement, isolated
input mutation, shared payload slots and both returned-domain guards. Nine
prototype rejections and three provider/order controls accompany it. Later
literal holdouts distinguish Core Fault from ordinary error, exercise private
helper collisions and Bool contracts, and refuse ungranted foreign execution.
Those later cases do not become preimplementation evidence.

## Generated opaque-owner gate

Run the [owner replay](tests/resources/owned/README.md#reproduce) with pinned
Core Lake. Its independently frozen oracle checks actual open/read/close order,
Err0, finalization and untouched trap outputs. Keep later holdouts, mutations,
provider refusals and tool pins separate from the original cohort.

## Private copyable outcome parameters

Use the [parameter corpus](tests/parameters/README.md) for pure call transport,
caller isolation and argument-swap controls. Run the owner replay with
`--binding direct --outcome-helpers` for cleanup across helper failures. Pure
value tests do not cover resource finalization.

## Immediately matched owner transitions

Use the [transition guide](tests/transitions/outcomes/README.md) for the
frozen runtime oracle, source refusals, mutation controls and exact reproduction
commands. Check both ordinary and modeled-trap custody; broader asynchronous
transitions remain outside this profile.

## Retained-input refusal

Run the [transition replay](tests/transitions/outcomes/README.md) with `--client retained` for refused
entry input and cleanup order. Keep ordinary error outcomes distinct from traps,
and preserve the original independent oracle and provider grants.

## Private retained-owner helpers

Run the [helper replay](tests/resources/helpers/README.md) for calls that retain
an explicit owner. Check helper failure, caller-selected finalization and
untouched trap outputs through actual Reference and native execution.

## Submission uncertainty and local ticket custody

Use the [ticket corpus](tests/resources/commit-ticket/README.md) for submission
uncertainty and local custody. Preserve original and later cases separately;
local receipt handling does not establish remote completion or cancellation.

## Retained-owner loops

Run the [real-file loop replay](tests/resources/loops/README.md) with both
strategies and pinned Core. Its independent cases cover zero iterations, EOF,
Err0, traps, continue, break and cleanup; retain source/foreign-grant refusals
and the admitted wrong-break mutation. The [nested-owner replay](tests/resources/nested/README.md)
adds ordered custody over two files. Its later holdouts and failed attempts
remain distinct from the original cases. The fixture guides own exact counts,
compiler matrices, commands and evidence pins.
