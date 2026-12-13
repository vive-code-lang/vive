# Return the selected match result

Use `return match` when the selected value is the function's result.
In the [complete example](../spec/examples/returned-match.vive), `choose`
succeeds for nonzero `n` and refuses for zero. `match try` calls it once
and binds the payload of the exit it takes.

```vive
pub fn run(n:N, mode:Mode):Out
  return match try choose(n)
    ok(value) => Out(value) + Out(mode)
    err(error) => (Out(10) + Out(error)) / (Out(1) - Out(mode))
```

With `mode = 1`, only the refusal arm divides by zero. The success arm
can return 3. If `choose` refuses, the division makes `run` refuse too.
Both arms are checked against `Out`.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/returned-match.vive run 2 1
./vive run surface/spec/examples/returned-match.vive run 0 1
```

```text
{"status":"ok","result":3}
{"status":"err","result":null}
```

[Match control flow](../spec/SPEC.md#s-outcome-015) · [Continue with a local result](scalar-match-values.md)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/returned-match.md)
