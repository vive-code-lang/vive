# Result propagation contract

Postfix `?` evaluates its operand once. `Ok(value)` supplies the next expression with `value`. `Err(error)` returns immediately from the function containing `?`, even when `error` is zero. The enclosing function may return a different success type, but its error type must match exactly. A caller that matches the helper's result can recover and continue. [Rule](../../spec/SPEC.md#s-result-005) · [Programs](program.vive)

From the repository root after `./dev build`, run the source checks first. For the full replay, put the pinned `lake` on your path and use a C compiler with address and undefined-behavior sanitizers.

```sh
python3 -m unittest surface.tests.component.test_propagation
work=$(mktemp -d)
python3 surface/tests/propagation/replay.py --lake lake --cc gcc \
  --artifacts "$work/propagation" --report "$work/report.json"
```

The independent oracle covers 337 callable cases across inline and shared lowering. It distinguishes an early error from an arithmetic trap by varying operand order, including in short-circuited expressions. The corpus also includes 28 scalar expectations, with 24 standalone clients and four invalid raw words checked at the callable boundary. [Oracle](oracle.py) · [Admission refusals](rejected.json)

The report compares Reference and native O0, O2 and sanitized output. Traps preserve the caller's output sentinels. The runner also changes a tag and edits a source expression to check that the oracle detects both changes. For calls holding a live resource, use the owner corpus to observe finalization. [Runner](replay.py) · [Owner replay](../resources/owned/README.md)

The freeze at `ec887f4` used `N(31) + 1` in two ordering cases. The compiler rejects that constant expression during checking. The corrected fixture calls a helper that overflows a bounded local during execution, preserving the original expected outcomes. [Original fixture notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/tests/propagation/README.md)
