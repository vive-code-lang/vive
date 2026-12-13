# Match several private record payloads

The test combines the [public producer](public/messages.vive) and
[scorer](public/observe.vive) in one module. Only the entry and its
result domain are public. Both record positions use the same type.
[A wider case](wide.vive) holds three independent trees of 128 Boolean
fields each.

Run `python3 -m unittest surface.tests.component.test_mixed_record_outcomes`
to replay the [17 original answers](CASES.json) and exercise the wide
case in Reference and both C interfaces. A checked narrowing failure
returns `err` and leaves pointer outputs untouched.

## Original qualification

The following results and restrictions apply to the recorded revisions.

Root adopts the [contract](CONTRACT.md) and freezes [literal cases](CASES.json)
before implementation under #343. Named private alternatives retain zero-to-three
logical fields; records flatten by checked scalar-leaf widths. Scalar/record/
scalar and two-record layouts preserve snapshots and selected-arm guards.
Seventeen manual rows and ten refusal recipes precede target execution. The
separate informed aggregate-width control is admission-only. The original freeze
preceded implementation. Public mixed/native record ABI, record errors, nested
outcomes and owning/host/generic fields remain excluded.

Historical #341 N08 private mixed exclusion is explicitly adopted as admission;
its original CASES remains unchanged. #342 N07 public mixed stays refused.
No raw-padding, efficiency or native-theorem claim follows.

Seven blind Source methods and one separate informed nested-payload exclusion pass.
Literal/manual values preceded implementation; the harness finished afterward
without inspecting code or outputs.74 focused methods pass in both Python modes
plus77 unit tests. Actual inline/shared replay passes34 Reference/68 native
observations at O0/O2. The [adoption and diagnostic review](ADOPTION.md) retains
historical exclusions and the first N02 forecast mismatch; scalar match errors
use the established S_MATCH category. No behavior value or original CASES changed.
Core code/build/ABI/source lock are unchanged; [raw receipts](../../OUTCOMES-20261112.md) now restore exactly.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_mixed_record_outcomes
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-mixed-outcomes \
  --lake .local/spec-tools/lean-4.19.0-linux/bin/lake \
  --packet surface/tests/records/outcomes/mixed
```
