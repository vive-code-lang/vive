# When a match can infer its result type

A brace expression needs one exact result type before the checker visits the
arms. A binding annotation or a typed parameter can supply it. With no
context, the checker looks for a type already known at the outermost
expression of an arm. All such types must agree. [S-OUTCOME-022](../spec/SPEC.md#s-outcome-022)

```vive
picked := match probe(gate) {
  Ok(value) => outer;
  Err(error) => Pair(7,safe(3,fail));
};
```

In this binding, the local `outer` and the constructor `Pair` both identify
the same record. A constructor for a second record with identical fields
would conflict with `outer`. The subsequent assignment to `outer` has no
role in deciding the type of `picked`. [Inferred binding](../tests/match-result-inference/candidate.vive) · [Explicit control](../tests/match-result-inference/control.vive)

## Resolving an ambiguous match

If every arm returns a bare integer, add a domain annotation on the binding
or an explicit conversion in an arm. The literal `2` could belong to several
domains. A payload with a declared type, a typed local, a Boolean literal, a
known observation under `await`, a constructor or a call with a known result
can supply the missing type. For a numeric predicate returning `Bool`, the
result is known but the call still needs its own numeric argument type.
[Recorded cases](../tests/match-result-inference/QUALIFIED.md) · [Predicate rule](../spec/SPEC.md#s-infer-007)

The compiler uses `matchResultAnchor` only when the surrounding context
leaves the result open. It reads the selected alternative's payload types
before consulting outer names, so a payload can shadow a local. A failed
scan with no known arm reports `S_INFERENCE`. Once the result type is
chosen, ordinary checking verifies all arms, including exhaustiveness and
each requested numeric instance. [Elaboration](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Elaboration/Expressions.lean)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/match-result-inference.md)
