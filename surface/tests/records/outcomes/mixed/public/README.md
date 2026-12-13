# Import a case containing two records

In [the producer](messages.vive), `Trio` holds a `Left`, a scalar and
a `Right`. Both records have the same fields. Swapping them fails checking.
[The caller](observe.vive) scores the selected case after replacing the
original value.

Run `python3 -m unittest surface.tests.component.test_public_mixed_record_outcomes`
to replay the [ten imported calls](CASES.json) through Reference and both C
interfaces. The tests also pass a complete case as a JSON input and
check the position of an invalid field.

## Original qualification

The following results and restrictions apply to the recorded revisions.

Root adopts the [contract](CONTRACT.md) and freezes [literal cases](CASES.json)
before implementation. Two public same-shaped records remain distinct nominals;
explicit helpers stay Source-only/native S_ENTRY. Ten #343 status histories are
explicit reuse, with eight privacy/nominal/arity/Core controls. Existing contextual
named constructors and qualified record constructors are used; no new lookup form.
Old #342/#343 N07 forecasts remain in original CASES with deliberate Source
adoption. Core/native record ABI and broader nested/owning/generic payloads remain
excluded. The original freeze preceded implementation; no token/performance/native theorem.

Seven reviewed Source methods pass, plus81 focused record methods in both Python
modes and77unit tests. Actual inline/shared Core/Reference/native replay passes20
Reference/40 native reused observations at O0/O2. The [adoption/calibration review](ADOPTION.md)
retains the original inline slot-limit failure and defining-API-scope correction.
No CASE recipe/value, compiler budget or native ABI changed. Core source/build/
ABI/review lock are unchanged. Raw development receipts are retained; they are not clean-source qualification.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_public_mixed_record_outcomes
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-public-mixed-outcomes \
  --lake .local/spec-tools/lean-4.19.0-linux/bin/lake \
  --packet surface/tests/records/outcomes/mixed/public
```

[Retained milestone](../../../PATTERNS-20261112.md) restores the raw development receipts exactly.
