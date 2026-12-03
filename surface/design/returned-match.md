# Explicit returned match statements

Use `return match` in a brace body when every alternative finishes the function.
Each arm computes an expression of the function's declared result type. Terminate
each arm and the whole statement with a semicolon. If computation should
continue after the match, bind its value instead. [Return rule](../spec/SPEC.md#s-outcome-015) · [Binding a match value](scalar-match-values.md)

```vive
pub run(n:N,mode:Mode)->Out {
  return match choose(n) {
    Ok(value) => Out(value)+Out(mode);
    Err(error) => (Out(10)+Out(error))/(Out(1)-Out(mode));
  };
}
```

Here `choose(n)` is called once. When `n = 2` and `mode = 1`, `choose`
returns `Ok(2)` and the function returns 3. With `n = 0` and the same mode it
selects `Err(0)` and traps in the division. The checker visits both arms for
types and exhaustiveness, and execution follows just the selected arm.
[Complete module](../tests/returned-match/candidate.vive) · [Explicit return in each arm](../tests/returned-match/control.vive)

The parser creates one return statement at each authored `=>`. Distinct source
positions let the ownership checker track which resources need cleanup on each
exit. The outer `return` and `match` retain their own positions for diagnostics
and edits. [Parser](../../core/Vive/Surface/Syntax.lean) · [Recorded checks](../tests/returned-match/QUALIFIED.md)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/returned-match.md)
