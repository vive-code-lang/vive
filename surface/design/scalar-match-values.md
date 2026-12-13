# Scalar match value joins

Bind a match result when every arm supplies a value and the function has more
work to do. In the example below, the body after the match can use `picked`
regardless of the selected tag. Its domain `Positive = 2..9` makes zero an
invalid initial value. [Expression match rule](../spec/SPEC.md#s-outcome-016) · [Complete module](../tests/scalar-match-value/candidate.vive)

```vive
pub run(n:N,mode:Mode)->Out {
  picked:Positive := match probe(n) {
    Ok(value) => value;
    Err(error) => Positive(2/(1-mode));
  };
  return Out(picked)+Out(mode);
}
```

The word lowering reserves a vacant result slot, evaluates `probe(n)` once
and branches on its tag. Each arm checks its result against `Positive` before
writing the slot and jumping to the common continuation. With `mode = 1`,
the `Err` arm traps before reaching that continuation. The `Ok` arm can still
succeed because its path skips the division. [Lowering in `Aggregate.matchValue`](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Aggregate.lean) · [Recorded executions](../tests/scalar-match-value/QUALIFIED.md)

The annotation supplies a known result type before the arms are checked.
It can be omitted here because the declared payload of `Ok` already has type
`Positive`. A match whose arms contain only bare numeric literals needs a
type from its context. [When the annotation is optional](match-result-inference.md) · [Joining a record](record-match-values.md)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/scalar-match-values.md)
