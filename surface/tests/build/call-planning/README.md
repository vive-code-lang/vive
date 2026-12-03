# Bounded automatic call planning

Use `deep8` to inspect how the compiler emits repeated scalar helper calls. Compare the plan and the emitted procedures with the [current call-sharing rules](../../../CALL_SHARING.md). The original scalar experiment had its own expansion budget and retry policy. Consult the pinned study when reproducing those decisions.

## Inspect the emitted procedure

From the repository root after [building the tools](../../../BUILDING.md), write the Core source and its map to a new directory. Run the Core checker to validate the emitted declarations. The [component tests](../../component/test_call_planning.py) check selection through the compiler.

```sh
scratch=$(mktemp -d)
./surface/vive emit-core-export surface/tests/build/call-planning/source.vive \
  --entry deep8 --calls auto --output "$scratch/export.vive" --map "$scratch/map.json"
core/.lake/build/bin/vive check "$scratch/export.vive"
python3 -m unittest surface.tests.component.test_call_planning
```

## Review the original comparison

The [contract](CONTRACT.md) and [cases](CASES.json) describe the inputs for the [historical runner](check.py). Its [qualification](QUALIFICATION.json) records the outcomes for each strategy at the tested revision. The [Linux evidence](../../../../docs/research/results/call-planning-linux.json) locates the saved inputs and outputs. See the [original analysis](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/call-planning/README.md) for build provenance and bundle accounting. Use the [call-sharing guide](../../../CALL_SHARING.md) when interpreting the current planner.
