# Choose the type of a match result

A new local without an annotation takes its type from the first
yielded value. The other arms must supply that type. In this
[inferred binding](../spec/examples/match-result-inference.vive),
`outer` has type `Pair`. The other arm constructs the same record.

```vive
  outer := Pair(2, 9)
  picked := match try fields.probe(gate)
    ok(_) => outer
    err(_) => Pair(7, fields.checked(3, reject)?)
```

A second record with identical fields still has a distinct type.
Compare the [annotated binding](record-match-values.md) or
[run the matching cases](../spec/examples/record-match-value.vive).

## Resolving an ambiguous match

A bare integer in the first arm can give the new local type `word`.
A later return expecting a domain cannot change that choice. Name
the domain on the binding to check every arm against it.

<!-- vive:check -->
```vive
pub domain Digit = 0..=9
variant Mark = Up | Down derive copy forget

pub fn read(up:bool):Digit
  mark := if up then Mark.Up() else Mark.Down()
  number:Digit := match mark
    Up => 1
    Down => 2
  return number
```

For an existing place or a `return match`, the destination already
supplies the type. [Match rule](../spec/SPEC.md#s-outcome-022)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/match-result-inference.md)
