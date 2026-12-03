# Scalar pattern bindings

A refutable binding lets the rest of the block use a payload after checking its alternative. Evaluate the right-hand side once. On a match, introduce the selected names. On a mismatch, the fallback can use earlier bindings and must return or transfer control to an enclosing loop. [Complete example](../../spec/examples/pattern-bindings.vive) · [Pattern rule](../../spec/SPEC.md#s-outcome-007)

```vive
Ok(count) := read_count(input) else { return Err(0); }
return Ok(count);
```

From the repository root after `./dev build`, check the example and test the current admission rules and both lowering strategies.

```sh
./surface/vive check surface/spec/examples/pattern-bindings.vive
python3 -m unittest surface.tests.component.test_pattern_bindings
```

For a helper called from a resource scope, use the composition corpus. For a binding and a marked owner in the same function, use the in-scope corpus. They cover source forms added after this initial scalar experiment. [Helper composition](../pattern-scope-composition/README.md) · [Patterns inside resource scopes](../pattern-in-scope/README.md)

The original contract froze 43 literal histories, 28 refusals and four admission controls. The retained replay recorded 172 Reference and 344 native observations across the candidate, control and both call strategies. Its receiver expects the original graph-wide refusal and requires the recorded source and Core tool revisions. Two missing provider declarations and a later diagnostic review have explicit correction records. [Frozen contract](CONTRACT.md) · [Cases](cases.json) · [Refusals](rejections.json) · [Setup correction](setup-corrections.json) · [Diagnostic review](diagnostic-review.json) · [Recorded replay](../../../docs/research/results/surface-pattern-bindings/summary.json) · [Historical reproduction command](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/pattern-bindings/README.md)
