# Pattern helpers and resource scopes

The reader fixture keeps the resource in the caller while a helper extracts a scalar payload. The helper's `else` returns an ordinary error. The caller's `?` then runs the marked cleanup policy before returning that error. [Complete reader fixture](sources/reader/keep.vive) · [Pattern rule](../../spec/SPEC.md#s-outcome-007) · [Custody rule](../../spec/SPEC.md#vc-004)

```vive
read_value(edit h:Reader) -> Result[Total,Code] {
  Ok(value) := read_reader(h) else { return Err(0); }
  return Ok(Total(value));
}

pub run() -> Result[Total,Code] {
  using keep h := open_reader();
  value := read_value(h)?;
  done := close_reader(h)?;
  return Ok(value);
}
```

From the repository root after `./dev build`, restore the research group for the provider prerequisites. Run the component suite to test called and unused helpers, imported constructors, nested scopes and current custody diagnostics. The in-scope corpus covers the later extension where a pattern appears in the same function as `using`. [Artifact restoration](../../../docs/artifacts/README.md) · [In-scope cases](../pattern-in-scope/README.md)

```sh
python3 scripts/artifacts.py restore research
python3 -m unittest surface.tests.component.test_pattern_scope_composition
```

The original 20 expectations were frozen at `bae5e3e6d`. Case C01 records the migration of the old unrelated-function refusal. The replay at `7c1d1be3e` produced 102 Reference and 204 native observations. The summary distinguishes the failed initial preflight, completed execution and later inspection of saved artifacts. [Contract](CONTRACT.md) · [Cases](cases.json) · [Provider preparation](../../../docs/research/results/surface-pattern-scope/preparation-summary.json) · [Runtime summary](results/summary.json) · [Tool and module follow-up](FOLLOWTHROUGH.md) · [Original study notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/pattern-scope-composition/README.md)
