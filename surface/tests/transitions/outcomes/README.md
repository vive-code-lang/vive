# Immediately matched owner transitions

The [cursor client](program.vive) calls `close_cursor(take live:LiveCursor, outcome:Mode)` and matches its `Closed` result. Both exits consume `live`. The successful arm receives a `HeldCursor`. The refused arm receives a `HeldCursor` and a cause, including zero. The client takes custody of the returned owner before checking the cause's domain. A failure at that check therefore runs `finish_held`. A trap *before* the close runs `finish_live`. [Provider](library.vive) · [Transition rules](../../../spec/SPEC.md#s-owner-002)

## Check the binding

Run from the repository root after `./dev build`. The [component tests](../../component/test_transition_bindings.py) vary the provider's input and output slots independently. For an emitted example, inspect the post-call branches of the generated Core file after checking it.

```sh
python3 -m unittest surface.tests.component.test_transition_bindings
out=$(mktemp -d)
./surface/vive emit-core-export surface/tests/transitions/outcomes/program.vive --entry run \
  --core-library surface/tests/transitions/outcomes/library.vive --output "$out/transition.vive"
core/.lake/build/bin/vive check "$out/transition.vive"
```

The [retained-input fixture](../retained/README.md) tests a different refusal path. The owner on that path occupies the original input slot. Compare both masks when changing the binding logic.

## Trace a transition

The [literal cases](cases.json) specify the observable effects. A close failure still returns custody of the held cursor. `finish_held` releases it and aborts the returned transaction, recording the two failures independently. Check that release occurs before abort, that a trap preserves the caller's output sentinels, and that the original live handle is consumed once. The [recorded replay](../../../../docs/spec/results/surface-owner-outcomes.json) includes modeled reference results and instrumented native provider events.

The [original replay instructions](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/transitions/outcomes/README.md) describe the initial direct-match profile and two subsequent layout holdouts. Its [frozen refusal](rejections.json) expects an error for binding `closed := close_cursor(live,outcome);` before the match. At `6110b25923` the frontend accepts that program, so the historical driver stops at `store-owning-outcome`. Consult the [current rules for owning results](../../../spec/SPEC.md#vc-003) when choosing an expectation for a new test.
