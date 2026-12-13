# Numeric ordering

Use `min(a, b)`, `max(a, b)`, `a == b`, `a < b` and
`x in low..=high` directly. The two operands must agree in type.
Minimum and maximum keep the integer domain. Membership includes both
endpoints and is false when they are reversed.

The [client](client.vive) compares signed and unsigned integers,
including two distinct domains with the same bounds.

<!-- vive:run -->
```sh
./vive run surface/tests/stdlib/order/client.vive --entry run_signed --inputs 2 5
```

```json
{"status":"ok","result":true}
```

## Replay the cases

```sh
python3 -m unittest surface.tests.component.test_std_order
python3 surface/tests/stdlib/order/run.py /tmp/vive-order
```

Choose a fresh output directory. The [runner](run.py) sends the
[14 literal inputs](CASES.json) to the typed host. Thirteen enter
Reference. The remaining input, 10 for a `Count` of 0 through 9,
is rejected with `S_INPUT`. A conversion inside the worker can
instead return `err`.

The [C observer](batch-body.c) calls each exported procedure through
its generated header. It checks the output canaries and records the
original slot on refusal. The driver builds the source package and
a client of its compiled archive with both `dev` and `release`
profiles. It removes the producer source before building the client.
The archive keeps the compiled workers. The 56 native observations
reuse the same 14 answers. See `report.json` in the output directory.

The [earlier qualification](QUALIFIED.md) covers a separate numeric
module and its [original client and runner](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/order).
