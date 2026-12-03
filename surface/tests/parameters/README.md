# Private copyable outcome parameters

A private helper receives a snapshot of the selected tag and its payload. Reassigning the parameter inside the helper leaves the caller's copy intact. The original 176 cases frozen at `3d04356` cover explicitly typed scalar Results and named outcomes, including zero-valued errors, nullary alternatives, ordered arguments and overflow in a helper. [Source](program.vive) · [Literal cases](cases.json) · [Outcome rules](../../spec/SPEC.md#s-outcome-001)

From the repository root after `./dev build`, run the current admission checks. For a runtime check of mixed parameter widths, repeated arguments and helper-local propagation, put the pinned `lake` on your path and use a C compiler with address and undefined-behavior sanitizers.

```sh
python3 -m unittest surface.tests.component.test_parameters
work=$(mktemp -d)
python3 surface/tests/parameters/holdouts.py --lake lake --cc gcc \
  --artifacts "$work/parameters" --report "$work/report.json"
```

These later holdouts exercise both lowering strategies, 24 Reference and 72 native callable observations, plus six standalone clients. For finalization across helper calls, the owner replay selects `owned.vive` with `--binding direct --outcome-helpers` and checks the thirteen original owner histories. [Holdout runner](holdouts.py) · [Owner client](owned.vive) · [Owner replay](../resources/owned/README.md)

The original `replay.py` checks the entire frozen refusal list. At `6110b259` it stops on `public-result-parameter` because the compiler accepts the source. The maintained component suite checks the newly accepted public Result and sum parameters and the inferred private parameter while preserving their earlier expectations in the frozen packet. [Component test](../component/test_parameters.py) · [Original refusals](rejections.json) · [Public ABI cases](../public-outcomes/README.md) · [Original study and mutation controls](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/parameters/README.md)
