# First cleanup binding controls

Use this replay to investigate the original role validator for acquiring, reading and finalizing one resource. It loads the [historical validator](https://github.com/vive-code-lang/vive/blob/b17b7a57b278b86afcef79b87287e9c3b01aca79/surface/compiler/bindings.py) from Git and queries the [Core library](library.vive) in your checkout. All its procedures can pass Core admission. The [17 expectations](cases.json) decide which procedure signatures fit the three cleanup roles, including the ordering of their actual arguments. A refusal describes a mismatch with a role.

From the repository root after [building the tools](../../BUILDING.md), with the pinned Lake on your path and the validator commit available in Git, run the [replay](replay.py).

```sh
scratch=$(mktemp -d)
python3 surface/tests/bindings/replay.py --report "$scratch/bindings.json"
```

The report identifies the validator revision, the observed eligibility for each case and three additional checks for argument order, input mutation and missing slots. See the [saved report](../../../docs/spec/results/surface-bindings.json) for the original observations. For current authored bindings and cleanup behavior, use the [owner tests](../component/test_owner_bindings.py) and [generated owner replay](../resources/owned/README.md).
