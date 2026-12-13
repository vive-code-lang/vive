# Bind a scalar from a match

Use `picked:Positive := match` when the function continues with a value
from the selected arm. In the [complete example](../spec/examples/scalar-match-value.vive),
`probe` returns a variant named `Reply`. Its `Err` tag is a successful
result of the call. The `?` propagates any refusal before the match.

```vive
pub fn run(n:N, mode:Mode):Out
  picked:Positive := match probe(n)?
    Ok(value) => value
    Err => Positive(2 / (1 - word(mode)))
  return Out(picked) + Out(mode)
```

Both arms must produce a value in `Positive`, from 2 through 9.
At `n = 3` the `Ok` arm supplies 3 and the caller adds `mode`.
At `n = 1` the `Err` arm runs. If `mode` is 1, division by zero
refuses before the addition.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/scalar-match-value.vive run 3 1
./vive run surface/spec/examples/scalar-match-value.vive run 1 1
```

```text
{"status":"ok","result":4}
{"status":"err","result":null}
```

[Match control flow](../spec/SPEC.md#s-outcome-016) · [Omit an annotation](match-result-inference.md) · [Select a record](record-match-values.md)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/scalar-match-values.md)
