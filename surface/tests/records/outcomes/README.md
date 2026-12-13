# Match a private record in a result

A caller can save a complete `Result<Pair,Code>` and then replace the
original. The public entries return scalar observations of the saved
value. The tests compare explicit and inferred generic calls, nested
payloads and each case of a named variant. See [the current source](values.vive).

Run `python3 -m unittest surface.tests.component.test_record_outcomes`
from the repository root to replay the [recorded answers](CASES.json).

For a caller that retains two resources across the match, see
[record payload cleanup](../../resources/record-payload-consumers/README.md).

## Original qualification

The following results and restrictions apply to the recorded revisions.

The [contract](CONTRACT.md), [Sources/cases](CASES.json) and a separate informed
nested-record payload are frozen before implementation. Root selects private
Result record-success/scalar-error payloads, plus private named arms with one
sole record payload; other arms keep legacy scalar/nullary forms. Construction,
snapshots, stored assignment, matching, forwarding and exact-error `?` remain
checked. Existing exact private input inference may learn a whole anchored
compound contract; results remain explicit. Context signatures retain strings.

Thirteen manual/reused rows and ten scope/type refusals precede execution.
Public compound declarations/helpers, Core prototypes, record errors, mixed
record/scalar arms, scalar-pattern record bindings, nested outcomes and outcome/
owner/loan/host/generic fields remain excluded. New private compound sums are
omitted from default exported API sum tables; legacy scalar API behavior is
unchanged and private context still closes all record/domain dependencies.

Inputs were frozen at `e4be671d2`. Eleven Source methods pass; actual
Core/Reference/native replay passes26 Reference/52 native observations over the
original13 manual/reused rows. Separate informed16 rows pass32 Reference/64 native
across both strategies and O0/O2, including nested payload/status-sensitive/local
anchor controls. These are separate cohorts, not extra original blind cases. No host record ABI, minimum2x, timing/size
or native theorem claim follows. The informed nested payload is separate from
the original thirteen rows and prevents fixed two-word payload assumptions.


A typed-local anchor exposed a real layout defect: before correction, the actual
Reference returned7 instead of the manually expected8. Derived parameter placement
is now rebuilt after inference from current record declarations, while layout
remains excluded from logical type equality. Before/after facts and first failed
replay are retained. Original Source/value/refusal fixtures remain unchanged.
The [assignment review](informed/ASSIGNMENT-REVIEW.md) separately retains a proposed
later S_INFERENCE diagnosis and the legitimate earlier S_TYPE refusal; no entry
fact was inferred, and no production fix or new blind case follows from it.

Forty-three focused normal methods,118 optimized methods and77 unit methods pass.
The prior resource-backed vector actor separately passes6 Reference/12 native
compatibility observations. Paired draft116/contract127 passes without Core code/
build/ABI/source-lock change. Internal origin tracing declines unqualified record
profiles; scalar observers do not directly inspect private inactive padding.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_record_outcomes
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-record-outcomes \
  --lake /path/to/lake --packet surface/tests/records/outcomes
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-record-informed \
  --lake /path/to/lake --packet surface/tests/records/outcomes/informed
```
