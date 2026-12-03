# Automatic planning for pure copyable graphs

Use `records.vive` after the [scalar planning check](../call-planning/README.md) to exercise a record passed through repeated helper calls. `shallow` calls the leaf once and `deep` reaches it through eight helper levels. The leaf saves a copy before overwriting its parameter. Inspect the plan separately from whether the caller receives the saved value.

## Inspect the emitted procedure

From the repository root after [building the tools](../../../BUILDING.md), write the Core source and its map to a new directory. Run the Core checker to validate the emitted declarations. The [component tests](../../component/test_call_planning.py) check selection through the compiler.

```sh
scratch=$(mktemp -d)
./surface/vive emit-core-export surface/tests/build/auto-copyable/records.vive \
  --entry deep --calls auto --output "$scratch/export.vive" --map "$scratch/map.json"
core/.lake/build/bin/vive check "$scratch/export.vive"
python3 -m unittest surface.tests.component.test_call_planning
```

## Review the original comparison

The [contract](CONTRACT.md) and [cases](CASES.json) describe the inputs for the [historical runner](check.py). Its [qualification](QUALIFICATION.json) records the outcomes for each strategy at the tested revision. The [Linux evidence](../../../../docs/research/results/auto-copyable-linux.json) locates the saved inputs and outputs. See the [original analysis](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/auto-copyable/README.md) for build provenance and bundle accounting. Use the [call-sharing guide](../../../CALL_SHARING.md) when interpreting the current planner.
