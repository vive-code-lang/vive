# Decide which error to return while closing files

The [worker](worker.vive) opens A and B, selects a record or a variant with a `match` expression, then closes B before A. A valid close error can replace an earlier error or leave it intact. Both policies check the close payload. If a conversion fails, the remaining file still closes and neither output word is published.

The [importing module](entry.vive) declares its own `finish`. Calls in the worker keep their original finalizer. The [provider](provider.vive) adapts the three C operations that open and close the files.

```sh
./vive check surface/tests/resources/compound-failure-scopes/entry.vive
./dev check surface --test component.test_compound_failure_scopes component.test_modular_compound_scopes
```

The tests compare the expressions with statement matches in separate helpers. They replay the [16 local cases](CASES.json) and [8 imported cases](../modular-compound-scopes/CASES.json). Reference uses the [finite provider](../stack-four/model.py). The [native observer](../stack-four/observer.c) opens real files and reports the event order, finalization counts, live handles and output words. For a trap, it reports an empty list of published words. The cases represent that absence with `null`.

The [draft instructions](https://github.com/vive-code-lang/vive/blob/909abda2/surface/tests/resources/compound-failure-scopes/README.md), [local qualification](QUALIFIED.md) and [modular qualification](../modular-compound-scopes/QUALIFIED.md) describe the earlier compiler.
