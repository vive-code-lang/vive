# Bounded signed scalar domains

Use the [signed scalar fixture](source.vive) to check the boundary between a
mathematical integer in Surface and its unsigned 64-bit representation in Core.
For example, `add(-5, 2)` returns `-3` to the CLI and publishes the word
`18446744073709551613` to a native caller. Each arithmetic intermediate has
to fit its declared domain. In `intermediate(x:Small)`, where `Small` ranges
from −3 to 3, `(x+3)-3` traps at the addition for `x=1`.

## Inspect a single result

After [building the compiler](../../../README.md), run these from the repository root.

```sh
example=surface/tests/numeric/signed/source.vive
./surface/vive run "$example" --entry add --inputs '[-5,2]'
./surface/vive run "$example" --entry identity --inputs '["-9223372036854775808"]'
./surface/vive emit-core-export "$example" --entry add --calls shared
```

Both runs return `status: "ok"`. The first `value` is the JSON number `-3`.
The second is the decimal string `"-9223372036854775808"`, which preserves the
full value for JSON consumers. In the emitted Core procedure, follow the
overflow check to the assignment to `v0` on success and to `_refused` on failure.

To observe an intermediate failure, run the following separately. It prints
`{"status":"trap"}` and exits 1.

```sh
./surface/vive run surface/tests/numeric/signed/source.vive --entry intermediate --inputs '[1]'
```

## Replay the scalar cases

For a quick check of the public JSON values and traps, run
`./dev check surface --test component.test_signed_domains`. It submits each
of the [20 mathematical input cases](CASES.json) to the Surface frontend,
which binds the Core words, runs Reference and decodes the result.

To check the C calling conventions too, use a checkout with the [pinned inputs](check.py) in Git history, the
[Core toolchain](../../../../core/lean-toolchain) on `PATH` and a system C
compiler. `./dev build` prepares the tools at the checked-out revision. Run the
receiver against a fresh output directory after the build completes.

```sh
./dev build
scratch=$(mktemp -d)
python3 -B surface/tests/numeric/signed/check.py "$scratch/signed" \
  --revision HEAD --lake "$(command -v lake)"
```

On success, the receiver exits 0 and records `"status": "passed"` in
`$scratch/signed/report.json`. Inspect `cli` for the mathematical value,
`reference` for the raw word, and `pointer` and `value` for the two native
calling conventions. The [20 literal histories](CASES.json) exercise both
inline and shared calls at O0 and O2. The [refusal table](NEGATIVES.json)
retains the original forecasts. Four source forms acquired support in later
profiles, so the receiver checks that they produce Core. Two source diagnostics
and four CLI input refusals still have their own expectations. The
[adoption record](ADOPTION.json) tracks the earlier diagnostic change.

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
