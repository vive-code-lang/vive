# Private consuming Source helpers

A private ordinary helper can take one synchronous owner, explicitly settle it,
and return a scalar/copyable outcome. Success and legitimate error zero both
consume the input. Argument traps precede transfer; afterward the helper owns
modeled-trap cleanup. Calls transfer only the innermost owner, preserving older
caller custody. Public consuming Source bodies and native owner exports remain
excluded; existing edit and provider-prototype behavior is unchanged.

Four Sources, five refusal recipes and eight manual histories were frozen before
implementation at b9e3fba8a. The [additive](additive/) caller-prefix/public-body
controls are post-freeze. [RESULTS.md](RESULTS.md) records actual behavior and the
[standalone metadata correction](STANDALONE-ADDENDUM.md).

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_take_helpers
.venv/bin/python -B surface/tests/collections/counted/modules/runtime.py /tmp/vive-take --packet surface/tests/resources/take-helpers --lake /path/to/lake
```

This uses the existing four-input/four-output allocator observer. Run with a fresh
output directory. The Source/Reference/native checks cover settlement, transfer,
traps before/after terminal operations and caller use after consuming calls;
allocator totals do not establish exact cleanup actors or pointer identity.
