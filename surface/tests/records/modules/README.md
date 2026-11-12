# Private records behind scalar module APIs

The [contract](CONTRACT.md) and [literal packet](CASES.json) are frozen before
implementation. Libraries keep their record types, constructors and helpers
private; public scalar wrappers retain the existing native ABI. Two private
`Pair` types with different fields must stay nominally distinct.

Root adopts the proposed privacy/type diagnostics in the contract. Sources and
numeric expectations remain independent of implementation. Eleven earlier
record histories and one collision replay are explicitly reused, not new
independent numeric histories. The input freeze is `d129a0a03`; the six independent Source methods now pass,
with two separately informed declaration-recheck controls. Actual module replays
pass 24 Reference and 48 native observations across inline/shared and O0/O2.
All runtime values are explicit reuse; these are finite development checks. First-failing guard-site qualification remains separate.

Public record transport, owners, nested/generic fields and field mutation remain
outside this slice. No performance, token-efficiency or general proof claim follows.


```sh
.venv/bin/python -B -m unittest surface.tests.component.test_record_modules
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-record-modules \
  --lake /path/to/lake --packet surface/tests/records/modules
```

Integration found two distinct failures. The compiler returned S_UNSUPPORTED for
an importing module's scalar field projection; graph-aware local AST handling now
reaches the intended S_TYPE check. The independent harness initially banned Git's
ordinary hash-object helper used by source revisions; its process guard now allows
only that exact read-only invocation. Sources, values and expected diagnostics
remain unchanged. The original failures are retained for the next evidence batch.
Thirty-seven focused methods, 23 optimized focused methods and 77 unit methods
pass. Native outputs were retired. Core code, ABI and reviewed source lock are
unchanged. Broad normal-tool/editor/cost campaigns remain separate.
