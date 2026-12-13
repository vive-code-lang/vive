# Settle, recycle and close

The [private typed function](finish.vive.in) takes a late duty and a receipt
anchored to the same slot. A stale receipt is spent, and `! late` returns
the original duty. A matching receipt settles the duty. If the generation
can advance, `recycle` issues a new permit and the caller closes it. If the
generation is exhausted, the operation retires without a new permit.

Both close exits consume the permit. The caller reports whether it acquired
a new permit, so both exits lead to `return 1`. Returning zero only when the
close refuses would lose that history. The [original cases](cases.json) and
[refusing callees](nested/continuations.json) distinguish these policies.
See [split completion](../split/README.md) for the earlier step that released
the backing and left the acknowledgement outstanding.

## Observe the actual generation

The [generation client](generation/finish.vive.in) reads the new permit before
closing it. Its [provider helper](generation/provider.vive.inc) unpacks and
restores the permit and publishes the generation word on both exits.
The [independent cases](generation/cases.json) include the final reusable
generation and retirement at the maximum word. The
[ambient-duty control](nested/ambient/direct.vive) reads the slot while the
caller still holds its settled duty.

## Replay

Build the [Core tools](../../../../core/README.md) and run from the repository
root. Choose new directories for the generated files.

```sh
python3 -m unittest surface.tests.component.test_operation_nested_modules
python3 surface/tests/operations/settlement/control.py --artifacts /tmp/read-settlement
python3 surface/tests/operations/source/check.py --core-tools-built-from HEAD --artifacts /tmp/settlement-neighbors \
  --corpus surface/tests/operations/settlement/rejections.json
```

The [runner](control.py) compares the typed clients and their hand-written
Core controls with independent expectations. It forces the close, measurement
and generation helpers to refuse, and checks which original inputs reveal
each deliberate policy error. The [two-word](observer.c) and
[three-word](generation/observer.c) native observers also check backing
release and untouched output sentinels after allocation denial. `CC` and
`CFLAGS` select the native profile. All receipts come from a scripted provider.

## Bind ordered results

The [pair client](nested/source/ordering/pair.vive.in) forwards the
provider's places by name, then returns two words in its declared order.
Reversing the provider's output slots while reusing previously emitted Core
can change the answer from `[7, 11]` to `[11, 7]`. With the edited provider,
the authored client binds the names again and still returns `[7, 11]`.

The [ordering receiver](nested/source/ordering/check.py) makes that edit in
place and reuses an actual earlier emission as a wrong-result control.
It also distinguishes renaming an output from moving it in the declaration.
The [C observer](nested/source/ordering/observer.c) checks both output words,
including the two unchanged sentinels after refusal.

```sh
python3 -m unittest surface.tests.component.test_operation_result_rows
python3 surface/tests/operations/settlement/nested/source/ordering/check.py --artifacts /tmp/read-order
```

The [nested experiments](nested/README.md) and
[earlier recipes](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/operations/settlement)
describe the pre-1.0 forms and their recorded runs.
