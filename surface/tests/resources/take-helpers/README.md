# Private consuming helpers

[The ordinary client](source.vive) builds a vector and transfers it to a
private helper. [Three checks](policy.vive) change where a narrowing
conversion can refuse.

- [During argument preparation](argument-trap.vive), the caller still has
  the owner. Its handler discards the vector. The `if !try invoke` arm
  handles refusal from a helper that has already entered.
- [Before settlement](before-terminal-trap.vive), refusal exits the
  helper’s `using backing` block and releases the vector.
- [After settlement](after-terminal-trap.vive), refusal has nothing left
  to release.

The [older-owner examples](additive/README.md) extend this with a second
live vector. Run from the repository root.

```sh
./vive run surface/tests/resources/take-helpers/source.vive observe 3 7 0 0
python3 -m unittest surface.tests.component.test_take_helpers
```

The call returns `[0,7,0,0]`. The component suite compares all eight
original histories and three additions through Reference and the original
[C observer](../../collections/vector/observer.c) at O0 and O2. It checks
allocation attempts, requested bytes, releases and untouched output words
on refusal.

## Draft qualification

The following results and the literal rejection edits in
[CASES.json](CASES.json) refer to the
[draft sources](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/resources/take-helpers).
The frozen observer calls a failed export `trap`. These conversion failures
have no machine fault and return `err` in Reference.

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
