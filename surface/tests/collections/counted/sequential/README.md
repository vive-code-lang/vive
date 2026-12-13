# Sequential opaque resource families
The [current examples and replay](../CONTRACT.md#current-clients) use the typed SDK.

## Historical packet

Count helpers can use distinct canonical resource families in sequence under
one checked provider. Only one Source owner may be live across the whole graph;
consume the first before acquiring the next. Every family keeps its defining-
module bindings/finalizer and every count helper takes exactly one `edit` input.
Equal Core layout never makes Source types interchangeable.

[CASES.json](CASES.json) and the five original Sources were independently frozen
before implementation at c89b3687e. Their original proposal/UNRUN labels remain
historical. [RESULTS.md](RESULTS.md) records actual checks and limits; separate
[additive](additive/) cases cover three families and two in one module.

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_count_sequential_families
.venv/bin/python -B surface/tests/collections/counted/sequential/runtime.py /tmp/vive-sequential --lake /path/to/lake
```

Use `--baseline` with a fresh output directory for the original while control.
The replay uses actual provider/Core/Reference/native tools in inline/shared and
O0/O2 modes. Its five-input scalar Result observer is distinct from the earlier
four-input Report observer. Native binaries are retired after their final use.

Success returns `(first+second)*seed`; ordinary failures identify the failing
phase. Source traps leave both output words unchanged and settle the remaining
owner. The observer does not directly expose partial item prefixes or prove
exact lifecycle ordering. Simultaneous owners, multiple providers, scopes,
host/operation mixtures, owning results and native owner exports remain excluded.
See paired S-ITER-002/S-MODULE-005, draft107/contract118.
