# Nested private copyable records

The [current component test](../../component/test_nested_records.py) replays all
seven original outcomes and the deeper copy in [the follow-up](informed/CASES.json)
using [typed record helpers](../inference/checked.vive). It also edits a nested
field after copying, passes a layout with 512 leaf fields through a helper,
and checks cycles and nominal mismatches. A missing field in a condition
is reported by name, just as it is in an arithmetic expression.

## Historical results

Independent [Sources and expected behaviors](CASES.json) are frozen before
implementation. Root adopts the [proposed contract](CONTRACT.md): same-module
acyclic record composition, nested snapshots and helper returns; cycles and wrong
nominals reject S_TYPE, excluded outcome fields and field mutation reject
S_UNSUPPORTED. Forward declarations are supported. Existing source/slot budgets
apply without a permanent two-level nesting limit.

Five manual runtime histories and two explicitly reused composition replays use
the existing scalar observer. Inputs were frozen at `e4856cd36` before implementation. Eight Source methods
pass. Actual Core/Reference/native replay passes 14 Reference and 28 native
observations across both call strategies and O0/O2. Five histories are manual;
two are explicit composition reuse.
Public record ABI, owner/loan/host/outcome/generic fields and mutable projections
remain outside the slice. No performance/token/native proof claim follows.


The [informed controls](informed/README.md) separately pass four-level helper/
projection transport (2 Reference/4 native reused observations) and bounded
512-leaf S_LIMIT refusal. They are additional controls, not original histories.
Thirty-one focused normal methods, 53 optimized methods and 77 unit methods pass.
Paired draft112/contract123 passes. No Core code/build/ABI/source-lock changes.
Private layouts use named field edges plus bounded flattened scalar leaves;
cycle/layout/context discovery is iterative. Native outputs were retired.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_nested_records
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-nested-records \
  --lake /path/to/lake --packet surface/tests/records/nested
```
