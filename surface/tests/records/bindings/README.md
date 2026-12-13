# Unpack a record

`unpack row left ready` consumes `row` and places its fields in declaration
order. Use `_` to [discard a field](discards.vive) or [`..`](trailing.vive)
to use the field names. For a [one-field wrapper](single.vive), name just
one destination. Unpack a nested record in a [second step](nested.vive).
See [record identity and fields](../../../spec/SPEC.md#s-record-001).

After building the Vive tools, run these checks from the repository root.
The second command also needs a C compiler and the pinned Lean toolchain.

```sh
python3 -m unittest surface.tests.component.test_record_bindings surface.tests.component.test_record_patterns
python3 surface/tests/records/bindings/check.py
```

The component tests replay the seven binding examples and the
[stored alternatives](../patterns/README.md) before and after Core export.
They check arity, nominal identity, scope and use after a consuming unpack.
The C client compares 37 outcomes, including untouched output places on
refusal. The [vector examples](actor/README.md) also compare six Reference
allocation and release histories.

The 15 pure binding outcomes come from [the original cases](CASES.json).
For the earlier syntax, source edits and results, see the
[original experiments](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/records/bindings).
