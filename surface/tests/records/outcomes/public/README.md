# Match a record result across modules

[The caller](observe.vive) imports two ways to return a pair from
[the producer](messages.vive). `bridge` maps the successful case of
`Result<Pair,Code>` to a scalar and preserves the error code. `named`
matches each case of `Reply`. The caller can replace a value after
saving a copy.

Run `python3 -m unittest surface.tests.component.test_public_record_outcomes`
to replay the [12 imported calls](CASES.json) and
[four scalar projections](informed/CASES.json). The test compares typed
Reference results with the C pointer and value interfaces. A checked
narrowing failure returns `err` and leaves pointer outputs untouched.

## Original qualification

The following results and restrictions apply to the recorded revisions.

Root adopts the [contract](CONTRACT.md) and freezes [literal cases](CASES.json)
before implementation. Public record/sum/domain dependencies close transitively;
explicit compound helper signatures are Source-only with native S_ENTRY. Scalar
wrappers and existing scalar Result transport retain their ABI. Imported matching,
construction, snapshots and exact-error propagation keep canonical identity.

Twelve earlier status-sensitive rows are explicit reuse; eight privacy/nominal/
Core scope controls remain fixed. Earlier private-slice N03/N04 exclusions are
deliberately adopted as Source admission, preserving their original CASES. No
Core prototype/mixed arm/record error/nested outcome/owner/host/generic or native
record ABI is added. The original freeze preceded implementation. The [adoption review](ADOPTION.md)
records the deliberate compatibility extension.

Separate informed scalar Result entry coverage is NEW record-program admission
through the unchanged legacy two-output ABI. Its independent observer first passes
an existing no-record baseline6 Reference/12 native. Original main rows, informed
coverage and observer baseline stay distinct. No efficiency/native theorem follows.

Seven independent Source methods pass; focused checks pass40 normal,99 optimized
and77 unit methods. Actual inline/shared Surface → Core → Reference/native replay
passes24 Reference/48 native main observations at O0/O2. The separate informed
scalar Result entry passes8/16; its no-record observer baseline passes6/12.
Core code/build/ABI/source lock are unchanged. [Raw development receipts](../../OUTCOMES-20261112.md) restore exactly; these are finite development
checks, not an exact clean-source qualification.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_public_record_outcomes
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-public-outcomes \
  --lake .local/spec-tools/lean-4.19.0-linux/bin/lake \
  --packet surface/tests/records/outcomes/public
```
