# Match a stored alternative

[The examples](program.vive) return a value from a `match` expression,
save a selected payload in an outer local, and use `break` or `continue`
in loop arms. A selected name belongs to its arm. In the
[owning example](owners.vive), matching consumes the whole value.
Only `Full` carries a vector, which that arm drops before returning.
See [stored alternatives](../../spec/SPEC.md#s-outcome-001) and
[matching while holding a reader](../pattern-in-scope/README.md).

Run these checks from the repository root after building Vive.

```sh
python3 -m unittest surface.tests.component.test_pattern_bindings surface.tests.component.test_pattern_binding_receiver
python3 surface/tests/pattern-bindings/replay.py
```

The tests compare the two implementations with [43 saved outcomes](cases.json),
including refusals. [The test adapter](wire.vive) decodes the original eight
words into typed arguments. Its checked conversions enforce the saved tag,
boolean and inactive padding conventions. These conventions belong to the saved
inputs. The C client checks that refusal leaves its output untouched. The replay
requires a Boolean status, eight unsigned input words and one output word
on success or none on refusal. It rejects duplicate JSON fields.

The component tests also replay a relocated export, check ownership on every
arm and exercise a long expression under an imported alternative. See the
[original experiment](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/pattern-bindings)
for the earlier binding syntax, refusal recipes and measurements.
