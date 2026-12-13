# Update a copy of a record

A `val` parameter gives the worker a local copy to change. A plain shared
parameter cannot authorize a write. Assigning a whole nested record can
reorder its fields without changing an earlier snapshot. Arithmetic such
as `(x.value + 3) - 3` checks the intermediate sum. See [the current source](updates.vive).

Run `python3 -m unittest surface.tests.component.test_record_field_replacement`
from the repository root to replay the [recorded answers](CASES.json).

## Original qualification

The following results and restrictions apply to the recorded revisions.

[Ten independent histories](CASES.json) were frozen at `37e3bfcfb` before code.
[Later static/fault controls](PLAN.json) preserve their separate chronology.
[Native qualification](QUALIFIED.json) at `62ba2527f` passes20Reference/40pointer/
40generated-value observations, four static refusals and both products of one
same-API wrong-field fault. All97 expected statuses match; runner/supervisor exit0,
162 compiled imports and exact tools remain stable. Affected89Source methods pass
normal/-O. The original N05 refusal and first51-method failures stay historical;
tests explicitly adopt the new admission without changing the frozen old packet.
Ten owned ELF files retired233,472 allocated bytes after all consumers finished.

The local incremental build association allows only the paired spec text changes
since the Core build. It is not a clean-room or native-correctness attestation.
[Raw132-member retention](../../../../docs/research/results/record-field-replacement-linux.json)
is verified after download, isolated restore and optimized saved inspection. Existing Core ABI, public schemas and standalone JSON
limits remain. No performance, token ratio or complete-deployment gain follows.
