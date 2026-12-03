# Borrowed host-ordering controls

The [ordering policy](fields/candidate.vive) decides whether an index can
serve a requested order. It compares the requested fields with the index
prefix. If every direction agrees, it returns `Ok(1)` for a forward scan.
If every direction is reversed, it returns `Ok(2)` for a reverse scan.
An empty order, a field mismatch or inconsistent directions returns
`Ok(0)`. Keep this successful ineligibility distinct from a provider’s
`Err(0)` and from a domain trap.

## Bounded Source frontend implementation

The policy borrows `Order` and `Index` from the [provider](algorithm/provider.vive).
Surface checks their public field schemas before it lowers the reads. From
the repository root, after `./dev build`, check the policy and exercise the
binding rules.

```sh
./surface/vive check surface/tests/host-ordering/fields/candidate.vive \
  --core-library surface/tests/host-ordering/algorithm/provider.vive --core-query compiled
python3 -m unittest surface.tests.component.test_host_bindings
```

Expect `status: checked` and `core_admission: not-run` from the CLI. The
binding tests cover nominal identity, input order and occupancy on each
ordinary exit. See the [host rules](../../spec/SPEC.md#host-data-and-foreign-calls)
for the source contract and the [ordering design](../../../docs/research/host-ordering-contracts.md)
for the comparison between host representations.

| If the change affects… | Start with |
| --- | --- |
| A direct length, field, text or direction read | [Direct-field replay](fields/README.md) and [field tests](../host-fields/README.md) |
| Capturing the two field descriptors before iterating | [Captured-root replay](captured/README.md) |
| Forwarding borrowed roots to Core helpers | [Source plan](source-plan.json) and [runtime replay](#first-source-runtime-replay) |
| Tag placement, payload guards or argument order | [Counterexamples](#abi-and-behavior-counterexamples) |
| Provider-aware edits or inspection | [Tool histories](#provider-aware-editing-and-context) |
| Comparing policy implementations or token costs | [Algorithm controls](algorithm/ablation/README.md) and [accounting](algorithm/accounting/README.md) |

## First Source runtime replay

The [runner](run_source_runtime.py) checks the generated Core, executes the
Reference observer and calls the generated Rust bindings at O0 and O3.
Use a clean checkout with its compiler tools built, Rust on `PATH`,
`LAKE` set to the absolute path of Core’s pinned Lake executable and
`CORE_BUILD_REVISION` set to the full commit that built the tools. The runner
reads pinned inputs from Git. Give it a new, ignored artifact path inside
the checkout.

```sh
python3 surface/tests/host-ordering/run_source_runtime.py \
  --lake "$LAKE" --core-tools-built-from "$CORE_BUILD_REVISION" \
  --artifacts .local/host-source-runtime
```

The [recorded run](../../../docs/research/results/host-source-runtime/summary.json)
at `3ab059929` used Core tools built at `69b1e55aa`. It covered 74 histories
across 15 Source cases. Two emission strategies produced 148 Reference
observations. Two optimization levels per strategy produced 296 native
observations. Four other admitted cases received admission checks only.
The Rust allocator observer counted calls during the policy invocation.
Object construction and comparison happened outside that interval.

## Fresh qualification after the Core handoff

The earlier [Core-only qualification](../../../docs/research/results/host-ordering/summary.json)
used the [36 ordering cases](behavior.json), [12 provider cases](provider-cases.json)
and [capture wrappers](capture.vive). For that path, [check_core.py](check_core.py)
produces the report consumed by [run_native.py](run_native.py) via
`--core-controls`. The [first Rust build failure and correction](native-corrections.json)
concerned the observer’s function signature. The
[original report guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/host-ordering/README.md) links the exact receipts, commands and failed
attempts for each stage.

## Source baseline and parser preparation

The [preimplementation baseline](../../../docs/research/results/host-source-baseline/summary.json)
records how check and API queries handled the prospective syntax. Consult
the [source plan](source-plan.json) for literal expectations. The later
runtime receipt above records execution of the admitted programs.

## Unsupported target product preservation

[check_targets.py](check_targets.py) tests refusal with both existing and
absent product paths. The [target receipt](../../../docs/research/results/host-source-targets/summary.json)
records the diagnostics and file state after each command.

## ABI and behavior counterexamples

[run_source_mutations.py](run_source_mutations.py) consumes the functional
report via `--functional-report`. The [mutation receipt](../../../docs/research/results/host-source-mutations/summary.json)
distinguishes signature mismatches, admitted programs that return a wrong
answer, and arguments refused at Core admission.

## Provider-aware editing and context

[run_source_tools.py](run_source_tools.py) changes source bodies, provider
bodies and import targets. The [tool receipt](../../../docs/research/results/host-source-tools/summary.json)
records changed answers on successful edits and checks protected files after
stale edits. An inspection can complete successfully while reporting
`surface-check-failed` in its response. Read the inspection status before
counting a program as admitted.
