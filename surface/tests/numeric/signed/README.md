# Signed integer histories

The [scalar program](source.vive) returns −3 for `add(-5, 2)`. At the native
word boundary the same signed value has bits `18446744073709551613`.
Every checked intermediate must fit the selected type. For instance,
`intermediate(1)` computes `(1 + 3) - 3` in `Small`, which admits −3
through 3. With `arithmetic trap`, the addition faults before the subtraction.

Run individual entries from the repository root after [building Vive](../../../README.md).

```sh
example=surface/tests/numeric/signed/source.vive
./vive run "$example" --entry add --inputs '[-5,2]'
./vive run "$example" --entry identity --inputs '["-9223372036854775808"]'
./vive run "$example" --entry intermediate --inputs '[1]'
```

The first two results are the JSON number `-3` and the decimal string
`"-9223372036854775808"`. The last call exits 1 with `{"status":"trap"}`.

## Replay the cases

```sh
python3 -m unittest surface.tests.component.test_signed_domains
```

The [test](../../component/test_signed_domains.py) uses the mathematical
inputs from each `CASES.json` for Reference and the independently recorded
word inputs for native C. On failure it checks that the pointer destination
keeps its previous value and the value return contains zero. Explicit
`arithmetic trap` preserves the earlier trap observations. Ordinary
checked arithmetic would refuse with `{"status":"err","result":null}`.

For records and variants, [ordinary functions](words.vive) reproduce the
historical word interface. They unpack the inputs, call the typed functions
and return the words in the packet’s order. These callers handle padding
explicitly. Their outputs give no guarantees about the memory layout of an
opaque native value.

Run the typed functions directly with record objects and tagged values.

```sh
signed=surface/tests/numeric/signed
./vive run "$signed"/records/source.vive --entry snapshot --inputs '[{"value":-5,"counter":17,"ready":true}]'
./vive run "$signed"/outcomes/inputs/source.vive --entry accept --inputs '[{"tag":"Item","payload":[-7]}]'
./vive run "$signed"/outcomes/source.vive --entry produce --inputs '[0,false]'
```

`snapshot` returns the original record and `accept` returns −7. The last
call succeeds with `{"tag":"Err","payload":[0]}`. Typed inputs have no
padding. Out-of-range fields and malformed Booleans produce `S_INPUT`
before the function runs.

The [original qualification programs and receivers](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/numeric/signed)
belong to the older compiler and calling conventions.

## Choose a focused replay

| Changed behavior | Cases to inspect |
| --- | --- |
| Arithmetic | [Products](product/README.md) check carrier and declared bounds. [Division and remainder](divmod/README.md) check truncation toward zero and the sign of the remainder. |
| Bit operations | [Bitwise operations](bits/README.md) check eager operands and nominal bounds. [Shifts](shifts/README.md) check signed right shift, checked left shift and counts from 0 through 63. |
| Composite values | [Records](records/README.md) preserve the signedness of each leaf. [Outcomes](outcomes/README.md) check active payloads, padding, matching and propagation. |
| Counted loops | [Scalar state](counts/README.md) and [record or outcome state](copyable-counts/README.md) combine signed accumulators with nonnegative endpoints. |
| Comparisons | The [predicate study](../../../../docs/research/math-corpus-coverage/experiments.md#qualify-a-signed-predicate-against-its-checked-export) states the theorem for the projection of `a > b` and describes its finite export checks. |

## Recorded scalar qualification

The [contract](CONTRACT.md) and original cases were frozen at `4fb35371d`.
The [report at `fdb4f5184`](QUALIFICATION.json) records 20 CLI observations,
40 Reference observations, 80 pointer calls and 80 calls using the generated
value header. The provenance of the prebuilt Core tools in that run is
unknown. The [retention record](../../../../docs/research/results/signed-scalar-linux.json)
locates the raw evidence. The [earlier development notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/numeric/signed/README.md)
preserve the intermediate failures, corrections and archived-C replay.
