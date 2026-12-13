# Pass a record through repeated calls

In [the example](records.vive), `shallow` calls `leaf` once and `deep` reaches it through eight levels. Each level calls the previous one twice and combines fields from the two results. `leaf` saves a copy before overwriting its parameter. Both entries return the original fields.

## Inspect the emitted procedure

From the repository root after [building the tools](../../../BUILDING.md), export the graph and run it with a signed value and the largest unsigned word.

<!-- vive:run -->
```sh
scratch=$(mktemp -d)
./surface/vive emit-core-export surface/tests/build/auto-copyable/records.vive \
  --entry deep --output "$scratch/export.vive" --map "$scratch/map.json"
./vive run "$scratch/export.vive" --entry deep --inputs '[{"value":-5,"counter":"18446744073709551615","ready":true}]'
```

The [record test](../../component/test_auto_copyable.py) compares the exported graph and the C snapshot with the first two histories in [CASES.json](CASES.json). The [signed tests](../../component/test_signed_domains.py) exercise the other four histories. The [arithmetic test](../../component/test_scaling_handoff.py) checks overflow in two frames that each bind 132 locals.

```sh
python3 -m unittest surface.tests.component.test_auto_copyable surface.tests.component.test_signed_domains surface.tests.component.test_scaling_handoff
```

## Review the original comparison

The [contract](CONTRACT.md) and [cases](CASES.json) describe the inputs for the [historical runner](check.py). Its [qualification](QUALIFICATION.json) records the outcomes for each strategy at the tested revision. The [Linux evidence](../../../../docs/research/results/auto-copyable-linux.json) locates the saved inputs and outputs. See the [original analysis](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/build/auto-copyable/README.md) for build provenance and bundle accounting. The [call-sharing guide](../../../CALL_SHARING.md) explains how exports preserve helper calls today.
