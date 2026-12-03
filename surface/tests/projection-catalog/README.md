# Private checked projection groups

A private group names provider procedures that share one Surface result
contract. In [the fixture](program.vive), both getters return a count, but
one borrows an `Order` and the other borrows an `Index`.

```vive
domain Count = 0..4294967295;
sum CountRead { Err, Ok(Count) }
core {host_order_count,host_index_count}->CountRead;
```

The [provider](../host-ordering/algorithm/provider.vive) supplies each
getter’s input name, nominal host type and success-only word output.
Surface supplies the meaning of that word through `CountRead` and checks
the `Count` bound even when the caller discards the result. See
[S-CATALOG-001](../../spec/SPEC.md#s-catalog-001) for the exact signature rules.

## Source to native output

From the repository root, after `./dev build`, check the group against its
provider and run the focused compiler tests.

```sh
./surface/vive check surface/tests/projection-catalog/program.vive \
  --core-library surface/tests/host-ordering/algorithm/provider.vive --core-query compiled
python3 -m unittest surface.tests.unit.test_projection_catalog \
  surface.tests.component.test_projection_catalog_source
```

The CLI should report `status: checked` and `core_admission: not-run`.
The tests compare the group with explicit prototypes, exercise
[refusals](rejections.json) and inspect the derived signatures in context.
Each signature points back to its group. Editing targets the declaration
in source. For Core admission and Rust execution, use the replay below.

## Reproduce

The [runtime runner](runtime.py) reads the frozen inputs from Git, checks
the provider and generated Core, then executes the Reference and Rust
observers. Use a clean checkout with its compiler tools built, Rust on
`PATH`, `LAKE` set to the absolute path of Core’s pinned Lake executable
and `CORE_BUILD_REVISION` set to the full commit that built the tools.
The artifact directory must be new and ignored by Git.

```sh
python3 surface/tests/projection-catalog/runtime.py \
  --artifacts .local/object-model-research/projection-catalog-runtime-fresh \
  --lake "$LAKE" --core-tools-built-from "$CORE_BUILD_REVISION"
```

To validate an existing receipt, [restore the research inputs](../../../docs/artifacts/README.md#restore-evidence)
and run `python3 -m unittest surface.tests.retained_evidence.test_projection_catalog_evidence`.
That suite checks the saved streams and detects changes to an answer or a
required guard.

## Qualified finite replay

The [contract](CONTRACT.md) and [13 literal histories](cases.json) were
frozen at `9bdabd7ed6`. The [runtime receipt](../../../docs/research/results/surface-projection-catalog/summary.json)
at `7856338a35` covers both the group and the explicit prototypes, each
under two emission strategies. That yields 52 Reference observations and
104 native observations across Rust O0 and O3. The cases include the
maximum count, an overflow in a discarded result and an empty order that
short-circuits before a failing index getter. The observer checks the ABI,
the result and the caller’s input after the call. The
[original report guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/projection-catalog/README.md) links the raw receipts and details each
observer’s limits.

## Separate controls and open gates

- For provider changes, [tools.py](tools.py) exercises a stale edit after a
  provider comment changes and a whole-graph refusal for an unreachable
  resource. The [receipt tests](../retained_evidence/test_projection_catalog_tools_evidence.py)
  validate the recorded inspection and edit responses.
- For source cost, the [accounting study](accounting/README.md) compares
  grouped declarations, explicit prototypes and a handwritten Core dispatcher.
  Its additional cases overlap the runtime corpus. The [counts](../../../docs/research/results/surface-projection-catalog/source-counts.json)
  distinguish the source file from the complete input, including provider
  and host definitions.
