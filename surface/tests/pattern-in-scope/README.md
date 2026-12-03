# Scalar patterns inside resource scopes

When a refutable binding follows `using keep` or `using replace`, a successful match continues with the selected payload and the live owner. A fallback that returns an error must account for the owner through its cleanup policy. The corpus compares the pattern with an explicit match under the same provider, including malformed payloads and cleanup failures. [Pattern rule](../../spec/SPEC.md#s-outcome-007) · [Custody rule](../../spec/SPEC.md#vc-004) · [Implementation study](IMPLEMENTATION.md)

From the repository root after `./dev build`, restore the research group for the provider prerequisites, then run the current compiler tests. [Artifact access and restoration](../../../docs/artifacts/README.md)

```sh
python3 scripts/artifacts.py restore research
python3 -m unittest surface.tests.component.test_pattern_in_scope
```

| Question | Evidence |
| --- | --- |
| Which branch should run and who owns each resource? | [Original contract](CONTRACT.md), [32 original histories](cases.json), [40 later histories](additions/README.md), [diagnostics](refusals.json) |
| Does the generated code preserve the observed result and finalizer order? | [Runtime receiver](RUNTIME.md) and [run summary](results/runtime-summary.json). Source `fbdfa48b5` produced 352 Reference and 704 native observations. |
| Did the ordinary tools emit the expected program after an edit? | [Generated programs](normal-products/README.md), [CLI and editor](normal-tools/README.md), [edited program replay](edited-runtime/README.md), [follow-up summary](results/followups-summary.json) |
| Why did the original implementation limit expansion? | [Budget derivation](BUDGETS.md), [decisions](DECISIONS.md), [source cost](SOURCE-COST.md), [elaboration review](ELABORATION-REVIEW.md) |

The first 32 expectations preceded implementation. The later 40 cases used the initial findings. Keep these groups distinct when adding cases or quoting results. Use the component test for current acceptance of the formerly refused C12 example. [Current checks](../component/test_pattern_in_scope.py) · [Pre-runtime notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/pattern-in-scope/README.md)
