# Match a result while holding a reader

[The examples](readers.vive) acquire a reader, install an `on fail` handler
and match a stored result. A typed `Err` still leaves the reader live.
The examples remove the handler with `on fail fail` before moving the
reader to [settle](provider.vive). The close consumes it on either exit.
Choose whether a close error should replace an earlier error. If a payload
fails a range check before normal cleanup, the handler closes the reader
and resumes the refusal. See [lexical cleanup](../../spec/SPEC.md#s-owner-012).

After building the Vive tools, run both checks from the repository root.

```sh
python3 -m unittest surface.tests.component.test_pattern_in_scope
python3 surface/tests/pattern-in-scope/check.py
```

The component tests use scripted replies for one read. They also exercise
scope, argument modes, ownership joins, consumed readers and native trust.
The C11 runner grants only [the callback module](../resources/failure-scope/loops/provider.vive). It
compares the results, inactive output places, provider call order, file identity,
acquisitions and releases against the original native histories.
`CC` selects the C compiler.

The [first 32 expectations](cases.json) predate implementation. The
current controls replay each with a local binding, an immediate match and
a helper call. The [40 later expectations](additions/cases.json) use
seven additional examples, for 136 observations per runner. The typed
runner checks the result or refusal. The native observer checks the
physical file and callback history.

## Earlier studies

The original restrictions, API snapshots and expansion budgets apply to
the revisions in the linked studies. The [earlier examples and
provider](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/pattern-in-scope)
include the original C12 refusal and its subsequent admission.

| Question | Evidence |
| --- | --- |
| Which branch should run and who owns each resource? | [Original contract](CONTRACT.md), [32 original histories](cases.json), [40 later histories](additions/README.md), [diagnostics](refusals.json) |
| Does the generated code preserve the observed result and finalizer order? | [Runtime receiver](RUNTIME.md) and [run summary](results/runtime-summary.json). Source `fbdfa48b5` produced 352 Reference and 704 native observations. |
| Did the ordinary tools emit the expected program after an edit? | [Generated programs](normal-products/README.md), [CLI and editor](normal-tools/README.md), [edited program replay](edited-runtime/README.md), [follow-up summary](results/followups-summary.json) |
| Why did the original implementation limit expansion? | [Budget derivation](BUDGETS.md), [decisions](DECISIONS.md), [source cost](SOURCE-COST.md), [elaboration review](ELABORATION-REVIEW.md) |
