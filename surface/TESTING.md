# Surface behavior and integration tests

Start with the smallest check that observes the behavior you changed. For a source diagnostic, check the code and original source span. For a change to lowering, run the generated Core through its reference interpreter and a compiled native program. For a host call, observe the caller’s result and any effects on its buffers or resources.

For an independent check of nested names with an installed SDK, run the
[lexical binding experiment](../docs/research/rattle.md#compare-a-place-with-a-shadowing-parameter).
It compares each execution with a source expectation, not just with another backend.

## Run a focused test

Run commands from the repository root with Python 3.11+ and the pinned Core toolchain. This example changes a private dependency after inspection and checks that the editor refuses the stale write even though the public API still matches. The expected summary is one test and `OK`. [Toolchain setup](../core/README.md#try-it) · [Module edit tests](tests/component/test_module_edits.py)

```sh
./dev check surface --test component.test_module_edits --match private_dependency
```

`--test` accepts a group (`unit`, `component` or `retained_evidence`), a dotted module, class or method name relative to `surface/tests/`, or a path to a test group or file. List several targets to share a build. Use `--match` with a substring or quoted glob to narrow the selection.

```sh
./dev check surface --test unit.test_parser surface/tests/unit/test_declarations.py
./dev check surface --test unit --match unfinished
```

The second command finds one parser test without loading component or evidence fixtures. Unit targets need only `surfaceCompiler` and Python's standard library. Other runs also build the Core tools and install the [authoring requirements](authoring/requirements.txt) in `.research-cache/dev/surface/` on first use or when the requirements change. Delete this directory to recreate the environment.

Omit `--test` to search all groups, or use `./dev check surface` to run everything. Discovery outside `unit` restores the `research` group. For individual targets that read release assets, [restore the inputs](../docs/artifacts/README.md#restore-evidence) first. The [runner](../scripts/surface_tests.py) distributes discovered modules across POSIX workers, keeps named tests together and exits unsuccessfully for an empty selection. [Native replays](tests/cross_layer/README.md) have their own entry points.

<a id="full-flow-execution-contract"></a>

## Test layers

The Make targets build the Surface compiler with `lake` on `PATH`. They default to `.venv/bin/python`. After running a component test through `./dev`, you can pass `PYTHON=.research-cache/dev/surface/bin/python` to reuse its environment. The component and evidence targets restore `research` automatically. [Make recipes](../Makefile)

Set `CC` to choose the native compiler for the [package fixtures](tests/fixtures/packages.py). For example, `CC=clang python3 scripts/specs.py --client package-signatures` builds and loads an archived package with Clang.

| What needs checking? | Target | What to observe |
| --- | --- | --- |
| One parser rule or independent model | `make test-surface-unit` | A syntax tree, source location or known answer for a small input. [Unit tests](tests/unit/) |
| Behavior across Surface stages | `make test-surface-component` | The result of loading, checking, editing or lowering a fixture through the compiled frontend. [Component guide](tests/component/README.md) |
| A saved qualification | `make test-surface-evidence` | The saved observations and their pinned inputs satisfy the packet’s validator. The observation date belongs to the original run. [Evidence validators](tests/retained_evidence/) |
| A generated executable | `make test-surface-core` | Typed input refusals, scalar outputs and error exits in Core Reference and native `-O0`/`-O2`, followed by the stored-variant provider replay. [Standalone runner](tests/cross_layer/README.md#standalone-programs) |
| A callable scalar export | `make test-surface-exports` | A Rust caller supplies runtime inputs to the compiled C export. Check status and value on success and the untouched output on refusal. [Export runner](tests/cross_layer/README.md#callable-exports) |

<a id="reference-tapes"></a>

For a batch of reference calls, the [reference tape guide](tests/cross_layer/README.md#reference-tapes) shows how to prepare a procedure once and bind each row’s inputs separately.

<a id="expanding-resource-and-concurrency-coverage"></a>

## Find a feature replay

Start with the family guide for the affected behavior. Each fixture owns its input corpus, replay command, tool requirements and evidence at the tested revision. Check today’s rule in the [Surface specification](spec/SPEC.md) and the [Core specification](../core/spec/SPEC.md).

The [current test adapter](tests/native.py) selects provider files and
asks the compiler for their checked frames. To repeat a dated comparison
of inline and shared calls or an experimental admission profile, run the
compiler and test adapter from the recorded Git revision.

| Change | Start here |
| --- | --- |
| Arithmetic, signed transport or inference | [Scalar oracle](tests/oracles.py), [domain conversions](tests/conversions/README.md), [signed values](tests/numeric/signed/README.md), [numeric schemes across packages](tests/inference/package-numeric-schemes/QUALIFIED.md) |
| Records, variants or error propagation | [Records](tests/records/README.md), [returned results](tests/results/README.md), <a id="private-copyable-outcome-parameters"></a>[outcome parameters](tests/parameters/README.md), [error propagation](tests/propagation/README.md) |
| Tags and structured outcomes | [Tag and payload slots](tests/outcomes/README.md), [structured errors](tests/structured/README.md), [public outcomes](tests/public-outcomes/README.md) |
| Pattern bindings and loops | [Pattern bindings](tests/pattern-bindings/README.md), [helpers inside a resource scope](tests/pattern-scope-composition/README.md), [binding within the scope](tests/pattern-in-scope/README.md), [counted iteration](tests/count-iteration/README.md) |
| Provider calls or build strategy | [Provider bindings](tests/libraries/README.md), [imported modules](tests/modules/README.md), [library groups](tests/build/library-group/README.md), [call planning](CALL_SHARING.md) |
| Checked edits or dependency inspection | [Editing workflow](EDITING.md), [source context](tests/context/README.md), [before/after execution](tests/cross_layer/README.md#checked-edits) |
| Public declarations and host bindings | [Interface queries](tests/interfaces/README.md), [named exports](tests/named-exports/README.md), [export groups](tests/export-groups/README.md) |
| Borrowed host fields | [Host fields](tests/host-fields/README.md), [index ordering](tests/host-ordering/README.md), [projection catalog](tests/projection-catalog/README.md) |
| Resource acquisition, cleanup or transfer | [Lifecycle controls](tests/resources/README.md), <a id="generated-opaque-owner-gate"></a>[generated owners](tests/resources/owned/README.md), <a id="private-retained-owner-helpers"></a>[retained helpers](tests/resources/helpers/README.md), <a id="retained-owner-loops"></a>[loops](tests/resources/loops/README.md), <a id="immediately-matched-owner-transitions"></a><a id="retained-input-refusal"></a>[transitions](tests/transitions/outcomes/README.md) |
| Private resource operations | [Vector wrapper](tests/collections/typed/guarded.vive), [client](tests/collections/typed/guarded_client.vive), [module checks](tests/component/test_opaque_modules.py) |
| Concurrent work or external operations | [Worker pair replay](tests/concurrency/scalar-pair/replay/README.md), [operation lifecycle](tests/operations/source/README.md), <a id="submission-uncertainty-and-local-ticket-custody"></a>[ticket custody](tests/resources/commit-ticket/README.md) |
| Library behavior at a caller boundary | [Byte order and short buffers](tests/stdlib/be/README.md), [allocation failure and release](tests/stdlib/HASH-NATIVE.md), [DefraDB index codec](tests/algorithms/storage-uvarint/document-index/README.md) |

<a id="first-scalar-corpus"></a>

## Independent expectations

Write the expected outcome from the contract before implementing its lowering. The [sum fixture](spec/examples/sum.vive) uses a loop. Its [oracle](tests/oracles.py) uses `n * (n + 1) // 2` within the declared input domain. At 20 the result is 210. The typed entry rejects 21 before the loop runs.

The [field update](tests/records/field-replacement/updates.vive) evaluates `(x.value + 3) - 3` in the domain -3 through 3. Its [literal cases](tests/records/field-replacement/CASES.json) catch an optimizer that cancels the two operations. Starting at 0, the intermediate value is 3 and the record comes back unchanged.

<!-- vive:run -->
```sh
./vive run surface/tests/records/field-replacement/updates.vive --entry intermediate --inputs '{"value":0,"ready":true}'
```

```json
{"status":"ok","result":{"value":0,"ready":true}}
```

At 1 the intermediate value would be 4. The procedure takes its error exit before subtraction. Both commands complete with exit status 0.

<!-- vive:run -->
```sh
./vive run surface/tests/records/field-replacement/updates.vive --entry intermediate --inputs '{"value":1,"ready":true}'
```

```json
{"status":"err","result":null}
```

<a id="regression-strength-and-ci"></a>

For a regression, retain the smallest discriminating input beside the feature. Use literal answers, a separately written model or an independent upstream implementation. Keep compiler imports in the harness and each route’s observed values separate from its expectations. For cleanup, check finalizer order and multiplicity on success, refusal and the relevant early exit. For cancellation, observe when a worker stops accessing the buffer. For a trap, distinguish the language outcome from a failing tool, signal or timeout. A deliberately changed guard in a temporary artifact can show whether the test detects the defect.

## Record a result

Report the source and tool revisions, host, command, selected cases, process exit status and completed stages. Inspect the report and retain the failure stage and counterexample if a run stops. Link a new observation from the owning guide, keeping the original cohort and later holdouts identifiable. When behavior changes, update the corresponding rule and its example in the same change. [Spec workflow](../docs/spec/README.md) · [Evidence storage](../docs/artifacts/README.md) · [Documentation standard](../docs/documentation.md)

The [earlier testing plan at `6110b259`](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/TESTING.md) records the initial scalar profile, resource milestones and reference timing comparisons.
