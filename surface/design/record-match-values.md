# Bind a record from a match

A match can yield a copyable record. The caller keeps a snapshot of
the selected fields. In the [complete example](../spec/examples/record-match-value.vive),
the assignment to `outer` after the match leaves `picked` unchanged.

```vive
pub fn run_pair(gate reject:Gate):Score
  outer := Pair(2, 9)
  picked:Pair := match try fields.probe(gate)
    ok(_) => outer
    err(_) => Pair(7, fields.checked(3, reject)?)
  outer = Pair(9, 2)
  return Score(picked.left) * 10 + Score(picked.right)
```

When `gate` is 0, the result is 29 regardless of `reject`. With
`gate = 1`, `fields.checked` either returns 3 or refuses. If it refuses,
the caller never assigns the new value of `outer`.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/record-match-value.vive run_pair 0 1
./vive run surface/spec/examples/record-match-value.vive run_pair 1 0
./vive run surface/spec/examples/record-match-value.vive run_pair 1 1
```

```text
{"status":"ok","result":29}
{"status":"ok","result":73}
{"status":"err","result":null}
```

`run_nested` in the same file selects a record containing a `Pair`.
If an owner is live beside the record, every continuing arm must
preserve the required cleanup. [Match rule](../spec/SPEC.md#s-outcome-021) · [Owned fields](owned-wrappers.md)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/record-match-values.md)
