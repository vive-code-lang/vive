# Variants across modules

[Two modules](outcomes.vive) declare a `Report` with the same alternatives. The [second declaration](other.vive) has its own identity. The client may call the first module directly or through [a bridge](bridge.vive). It cannot return the second module’s value as the first module’s type.

Inspect the selected result and run the component tests from the repository root.

```sh
./vive core-api surface/tests/modules/outcomes/entry.vive --within --select direct
python3 -m unittest surface.tests.component.test_module_outcomes
```

The query shows each alternative of `a.Report` in order. Moving the sources or editing a private helper preserves the selected declaration. Reordering alternatives changes the stored tag. The component tests also exercise public nested inputs, names shared by a helper and an alternative, and forwarding a private value without naming its type.

## Replay both clients

Use [the module replay](../README.md#replay-reference-and-native-behavior) with `--corpus outcomes`. The [client](entry.vive) and its [counterpart without the local Value helper](clean.vive) each run [80 literal cases](cases.json) and [eight binding cases](binding-holdouts.json). The [authored observer](observe.vive) reads the stored tag, converts active fields to words and supplies zeros for inactive fields. The [original C caller](../../propagation/transport.py) checks untouched outputs on refusal. This exercises the word interface of the observer. It does not prescribe the memory layout of a variant.

The replay checks [eight lookup failures](lookup.json) and an admitted change from `Report.Pair(0, 1)` to `Report.Pair(1, 0)`. Reference and native must both detect the swapped payload. The [original thirteen refusals](rejections.json) and [draft programs](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/modules/outcomes) remain available with their original rules and diagnostics.

## Scalar-helper binding holdout

The original eighty cases passed actual Core/Reference/native at `a83ac44d`.
A later inspection found that a scalar-returning helper sharing a tag name lost
private outcome-input inference in an unannotated local binding; renaming only
the helper admitted the same program. The eight [binding holdouts](binding-holdouts.json)
are frozen before that repair. Unknown argument contexts must remain conservative;
a definitively scalar binding must use its known function-result contract.
The original corpus and its execution pin remain separate.

## Recorded execution

The [initial cohort](../../../../docs/spec/results/surface-module-outcomes-initial.json)
ran at `a83ac44d`: 320 Reference /960 native observations per compiler. The
[complete follow-up](../../../../docs/spec/results/surface-module-outcomes.json)
ran at `19810400`, with Core tools built from `a83ac44d`: 352 Reference /1,056 native
observations per compiler. Both use Clang/GCC, both roots and lowering strategies,
O0/O2/ASan+UBSan, thirteen located refusals and an admitted swapped-payload control.
All 352 follow-up sanitizer execution stderr files per compiler are empty;
compiler/export streams are separate. Full records and strict corruption checks
are retained. These finite observations are not a general compiler/native proof,
resource-module claim, performance result or source-token saving.
