# Closed private scalar records

In the [current test programs](../component/test_scalar_records.py), a helper
receives a copy of a record. Assigning to its parameter must preserve the
caller's fields.
The [contract](CONTRACT.md) defines how construction in declaration order,
field reads, assignment and calls preserve snapshots of typed values. The
[literal cases](CASES.json) include guard failures and a four-field record
that exposes incorrect field placement. Use the [Surface specification](../../spec/SPEC.md)
for the current language rules.

## Run the private record tests

From the repository root, with the [pinned toolchain](../../../core/README.md#try-it),
check typed declarations, diagnostics and execution.

```sh
./dev check surface --test component.test_scalar_records
```

The test runs the 11 original cases through the reference reader and native
exports at `-O0` and `-O2`. Set `CC` to choose a C compiler. A separate
case gives the two constructor arguments distinct failure outcomes so their
evaluation order is observable. The [original source](source.vive) and
[replay script](runtime.py) record the earlier braced language.

## Choose a related fixture

| Behavior under test | Fixtures |
| --- | --- |
| Visibility and input types across modules | [Private helpers](modules/README.md), [public fields](public/README.md), [private input inference](inference/README.md) |
| Keeping a field value after an assignment | [Nested records](nested/README.md), [field replacement](field-replacement/README.md), [byte storage](byte-roots/README.md), [byte storage across modules](byte-modules/README.md) |
| Extracting fields from one evaluation | [Record bindings](bindings/README.md), [conditional payload bindings](patterns/README.md) |
| Matching or forwarding a record in an outcome | [Private](outcomes/README.md), [public](outcomes/public/README.md), [mixed scalar and record payloads](outcomes/mixed/README.md), [public mixed payloads](outcomes/mixed/public/README.md), [error records](outcomes/errors/README.md) |
| Passing fields through native entry points | [Plain records](native/README.md), [outcome producers](native-outcomes/README.md), [outcome inputs](native-outcome-inputs/README.md) |
| Field access during resource use | [Resource helpers](field-resources/README.md), [cleanup scopes](field-scopes/README.md), [one-owner wrapper ledger](owned-wrappers/README.md) |

## Original qualification

The private scalar cases were frozen at `51142a5fb`. The original run
covered ten source and context tests and eleven hand-written behaviors,
yielding 22 reference and 44 native observations. Its public callers passed
scalars around private record operations. See the [milestone](MILESTONE-20261112.md)
and [parser filename correction](PARSER-SOURCE-ADDENDUM.md) for the original
scope and the later correction to diagnostic expectations.
