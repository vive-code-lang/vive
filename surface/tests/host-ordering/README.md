# Borrowed host-ordering controls

The [ordering policy](ordering.vive) decides whether an index can
serve a requested order. It compares the requested fields with the index
prefix. If every direction agrees, it returns `Ok(1)` for a forward scan.
If every direction is reversed, it returns `Ok(2)` for a reverse scan.
An empty order, a field mismatch or inconsistent directions returns
`Ok(0)`. Keep this successful ineligibility distinct from a provider’s
`Err(0)` and from a failed conversion.

## Run the policy

The [policy](ordering.vive) imports the public `Order` and `Index` schemas
and the [Core worker](../../../core/bench/defradb-ordering/host.vive).
After `./dev build`, run these commands from the repository root.

```sh
./vive run surface/tests/host-ordering/ordering.vive --entry direct \
  --inputs '[{"conditions":[{"fields":["sku"],"desc":false}]},{"fields":[{"name":"sku","desc":true}]}]'
python3 -m unittest surface.tests.component.test_host_bindings surface.tests.component.test_host_source
```

You get `{"status":"ok","result":{"tag":"Ok","payload":[2]}}`.
Change the entry to `captured` to read the two root slices once before the
loop, or to `through_core` to forward the roots to `ordering_host`. The
tests run these entries and an importing caller on all 36
[ordering inputs](behavior.json). JSON supplies fixed snapshots. For getter
order and changes between reads, run the [Rust field tests](../host-fields/README.md).

[Other callers](outcomes.vive) narrow both outcomes of the
[control providers](provider.vive). An in-range error becomes a successful
`Read.Err` value. A failed conversion refuses the outer call, even when the
caller discards the value. See the [host rules](../../spec/SPEC.md#host-data-and-foreign-calls)
and [ordering design](../../../docs/research/host-ordering-contracts.md).

## Earlier studies

These studies use the source files and tools at their cited revisions.

| If the change affects… | Start with |
| --- | --- |
| A direct length, field, text or direction read | [Direct-field replay](fields/README.md) and [field tests](../host-fields/README.md) |
| Capturing the two field descriptors before iterating | [Captured-root replay](captured/README.md) |
| Forwarding borrowed roots to Core helpers | [Source plan](source-plan.json) and [runtime replay](#first-source-runtime-replay) |
| Tag placement, payload guards or argument order | [Counterexamples](#abi-and-behavior-counterexamples) |
| Provider-aware edits or inspection | [Tool histories](#provider-aware-editing-and-context) |
| Comparing policy implementations or token costs | [Algorithm controls](algorithm/ablation/README.md) and [accounting](algorithm/accounting/README.md) |

## First Source runtime replay

The [original runner](run_source_runtime.py) checked the generated Core,
executed the Reference observer and called the generated Rust bindings at
O0 and O3.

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
