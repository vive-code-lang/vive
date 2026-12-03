# Closed private scalar records

In the [private record fixture](source.vive), a helper receives a copy of a
record. Assigning to the helper's parameter must preserve the caller's fields.
The [contract](CONTRACT.md) defines how construction in declaration order,
field reads, assignment and calls preserve snapshots of typed values. The
[literal cases](CASES.json) include guard failures and a four-field record
that exposes incorrect field placement. Use the [Surface specification](../../spec/SPEC.md)
for the current language rules.

## Run the private record tests

From the repository root, with the [pinned toolchain](../../../core/README.md#try-it),
check source diagnostics, typed declarations and lowering.

```sh
./dev check surface --test component.test_scalar_records
```

To test the values observed by callers, build the tools and use the
[runtime replay](runtime.py). Set `LAKE` to the absolute path to the pinned
Lake executable and put the system `clang` on `PATH`.

```sh
./dev build
run_dir=$(mktemp -d)
python3 -B surface/tests/records/runtime.py "$run_dir/records" --lake "$LAKE"
```

The replay creates `$run_dir/records`, lowers each accepted source with
inline and shared calls, checks the generated Core, and compares reference
and native results at `-O0` and `-O2` with the literal cases. Inspect
`records/report.json` under the run directory for the status, individual
commands and the first failure. When testing which guard fails first, compare
the reference fault site. A native failure flag and an untouched result only
show that the call failed before publishing a result.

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
