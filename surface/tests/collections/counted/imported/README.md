# Importing-module retained-edit count helpers
The [current examples and replay](../CONTRACT.md#current-clients) use the typed SDK.

## Historical packet

Independent #331 inputs frozen before implementation on November 12. The canonical
bag module is the unchanged explicit-while control from the earlier module study.
New count helpers live in an importing application or public policy module.
They retain exactly one explicit owner and call only public family operations.
Public owner helpers stay Source-only; no new grammar or Core ABI is proposed.

[CASES.json](CASES.json) retains six positive source shapes, six refusal recipes
and H01–H06 explicitly reused from the earlier packet. The reused numeric,
allocator, cleanup and captured-bound histories are not new independent behavior
histories. Scope/host/operation mixtures, multiple families/providers, owning
results and acquiring caller loops remain excluded.

The independent author parsed AST/JSON and assembled literal inputs without
reading or running the compiler. Root's initial Source-only run confirms the
current count profile rejects the new helpers; while/nominal-neighbor controls
remain admitted/refused as specified. The original freeze was published at
`1d29ac8c6`. Implementation now passes
12 independent methods per Python mode and actual provider/Core/Reference/native
checks; see [RESULTS.md](RESULTS.md) and the [map correction](MAP-ADDENDUM.md).
The preparation-time CASES status remains unchanged as historical context.

Run the new Source-only methods:

```sh
.venv/bin/python -B -m unittest surface.tests.component.test_count_imported_helpers
```

The shared runtime harness accepts this independent packet:

```sh
.venv/bin/python -B surface/tests/collections/counted/modules/runtime.py /tmp/vive-count-imported --packet surface/tests/collections/counted/imported --lake /path/to/lake --cc /path/to/clang
```
