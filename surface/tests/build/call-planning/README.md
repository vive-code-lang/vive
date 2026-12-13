# Repeated helper calls

Use `deep8` to inspect how an [export](../../../CALL_SHARING.md) preserves its helper calls. The current fixture reproduces the six independent histories.

## Inspect the emitted procedure

From the repository root after [building the tools](../../../BUILDING.md), write the Core source and its map to a new directory. Run the Core checker to validate the emitted declarations. The [component tests](../../component/test_call_planning.py) check selection through the compiler.

```sh
scratch=$(mktemp -d)
./surface/vive emit-core-export surface/tests/build/call-planning/source.vive \
  --entry deep8 --output "$scratch/export.vive" --map "$scratch/map.json"
core/.lake/build/bin/vive check "$scratch/export.vive"
python3 -m unittest surface.tests.component.test_call_planning surface.tests.component.test_call_plan_diagnostics
```

In the map, the two calls to `d7` in `d8` share a source line.
Each points to its own operand's column. The emitted `deep8` returns 256
when its input is 0.

## Review the original comparison

The [contract](CONTRACT.md) and [cases](CASES.json) describe the inputs for the [historical runner](check.py). Its [qualification](QUALIFICATION.json) records the outcomes for each strategy at the tested revision. The [Linux evidence](../../../../docs/research/results/call-planning-linux.json) locates the saved inputs and outputs. See the [original analysis](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/call-planning/README.md) for build provenance and bundle accounting. Use the [call-sharing guide](../../../CALL_SHARING.md) when interpreting the current planner.
