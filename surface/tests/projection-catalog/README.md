# Checked host counts

[The count selector](counts.vive) reads either an order or an index. Each
[Core getter](../host-ordering/algorithm/provider.vive) publishes a
`word` on success. A private function converts the word to `u32` before
constructing `CountRead.Ok`. Getter refusal produces `CountRead.Err`.
If the conversion fails, the selector itself refuses.

Use a direct field read such as `u32(order.conditions.len)` when the
source owns the policy. This fixture imports callable providers so the
tests can change one getter at a time. See [host selections](../../spec/SPEC.md#s-catalog-001)
and the [ordering policy](../host-ordering/README.md#run-the-policy).

## Run a selection

After `./dev build`, run these commands from the repository root.

```sh
./vive run surface/tests/projection-catalog/counts.vive --entry select \
  --inputs '[3,{"conditions":[]},{"fields":[]}]'
python3 -m unittest surface.tests.unit.test_projection_catalog \
  surface.tests.component.test_projection_catalog_source
```

The example returns `Ok(0)` without calling the index getter.

| Mode | What the selector does |
| --- | --- |
| 0 | Return the order count. |
| 1 | Return the index count. |
| 2 | Read and check the order count, discard it, then return `Ok(0)`. |
| 3 | Read the order count. Query the index only after a nonzero successful count. |

The component suite replays the [13 original cases](cases.json) in
Reference. It substitutes individual [provider bodies](../host-ordering/algorithm/controlled-source-plan.json)
in a temporary copy of the source tree. The tests distinguish ordinary
getter refusal from an overflow, including overflow in a discarded value.

## Original qualification

The [original source](program.vive) used a private group declaration.
The [runner](runtime.py) and the results below belong to the cited
revisions.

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
