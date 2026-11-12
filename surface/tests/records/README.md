# Closed private scalar records

`record Pair { left:Count; ready:Bool; }` declares a nominal scalar product.
`Pair(n,true)` constructs it in declaration order; `pair.left` reads a field.
Locals/copies/whole assignment and explicit private helper parameters/results
are snapshots. No sum tag, heap allocation or public native record ABI is needed.
The positional constructor is a development convention, not production freeze.

Sources and eleven manual behaviors were frozen at51142a5fb. Ten Source/context
methods pass; actual22 Reference/44 native observations pass across inline/shared
and O0/O2. Constructor guards, copies, assignment, private parameter mutation,
returned snapshots, nominal/arity/field errors and a four-field discriminator
are covered. Parser-stage filename assertions were corrected separately; original
Sources, values and diagnostic codes remain unchanged. First-failing guard-site
forecasts stay separate: nativefalse/sentinels alone are not order evidence.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_scalar_records
.venv/bin/python -B surface/tests/records/runtime.py /tmp/vive-records --lake /path/to/lake
```

[Private library records](modules/README.md) now compose behind public scalar
wrappers with canonical identities and private constructor/type/helper visibility.
[Nested private products](nested/README.md) now compose acyclic same-module
records with recursive snapshot/projection/helper semantics and bounded layouts.
[Public copyable Source records](public/README.md) now expose closed field
contracts, imported constructors and explicit Source-only record helpers. Selected
scalar native wrappers retain their ABI. Native record ABI, generic/outcome/owner/
loan/host fields and field mutation remain deferred. Existing budgets apply without a fixed3fieldlimit.
Public scalar entries keep the existing two-input/one-output ABI. Private helper
context includes ordered record fields and numeric dependencies. No minimum2x,
size/speed, full-language or native theorem claim follows.


[Irrefutable field bindings](bindings/README.md) use `(left,ready) := value;`
(or `(only,)` for a one-field record), preserving exact snapshot types and guarded
RHS evaluation. The separate checked-provider vector actor distinguishes one RHS
effect from a deliberately duplicated policy; pure and actor histories stay distinct.


[Private record-bearing outcomes](outcomes/README.md) compose record success/
named payloads with stored snapshots, matching, forwarding and exact-error `?`.
[Closed public Source outcome contracts](outcomes/public/README.md) share those
values through imported helpers with transitive public schemas and native S_ENTRY.
[Private mixed payloads](outcomes/mixed/README.md) combine records and scalar
fields while keeping logical arity separate from flat storage.
[Closed public mixed contracts](outcomes/mixed/public/README.md) expose those
logical schemas through Source helpers; native record ABI remains separate. Derived word placement is rebuilt after inference, independently of logical type identity.

[Structured Result errors](outcomes/errors/README.md) retain copyable fault
snapshots through exact `?` forwarding, including different success widths.
Fault records stay Source-only on either boundary; scalar Err0 transport stays
unchanged. Native record ABI and resource-bearing fields remain separate.

[Refutable record payload bindings](patterns/README.md) capture exact record
snapshots using existing Result/named pattern syntax and terminal fallback.
Logical arity, scope and native boundaries stay checked; broader using/resource
composition and general call-count evidence remain separate.
