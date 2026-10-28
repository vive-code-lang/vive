# Vive Core typed-storage scalar primer

Return one complete source file and no explanation. Implement the requested
contract as procedure `solve`, using only ordinary scalar typed storage. Input
order is the order in the task. Refusal uses `return err`, not a returned zero.

```text
import storage
proc double in n:word result?:word ok = result err =
  le n 7 else failed
  mul result n 2
  return ok
failed:
  return err
end
proc solve in n:word result?:word ok = result err =
  call double n result -> done failed
done:
  return ok
failed:
  return err
end
```

Source is line oriented, with no braces or semicolons. `word` is unsigned 64-bit.
Live inputs use `name:word`; the one result uses `name?:word` (vacant at entry).
`ok = result` retains all live inputs and returns the now-live result;
`err =` retains inputs and leaves the result vacant. Define named vacant locals
with `locals x:word y:word` before instructions. Every local must be vacant at
each return: `drop x` vacates a live word. Drop only live slots. Incoming words
must have the declared occupancy on both exits. The checker tracks occupancy
at control-flow joins. `val n:word` is also supported for a private input copy;
it is unnecessary when leaving the input unchanged.

Word instructions use operands that are live slot names or unsigned literals,
not expressions. Destinations must be declared; they may be vacant or already
live. Inputs are read before the destination is written, so aliasing is allowed:

- `set dst value`
- `add dst a b`, `sub dst a b`, `mul dst a b`: unsigned 64-bit wrapping arithmetic.
- `select.eq dst a b yes no`, `select.lt`, `select.le`: choose a word from the
  comparison. Both alternatives are live operands or literals.
- `eq a b else label`, `lt a b else label`, `le a b else label`: fall through if
  true; jump to the named label otherwise. These comparisons are unsigned.
- `jump label`, labels as `name:` on their own line, `return ok`, `return err`.
- `call helper arg1 arg2 result -> success failure`: branch to labels according
  to the helper's ordinary exit. Define the helper as another procedure. Each
  actual maps to the corresponding formal; its exit occupancy applies at the
  respective branch. Literal/repeated scalar inputs are admitted for helpers
  certified to retain them. Output slots remain distinct from inputs.

All names are case sensitive. Loops use labels and branches. The source must
guard each incoming word to its requested range, including Bool 0..1. Guard
underflow and any intermediate overflow relative to the requested domain;
proved bounds can avoid redundant guards. Core does not infer a numeric domain
from `word`. A failed solve must take `err` with its result vacant; do not write
it before a potentially failing operation unless you drop it on failure.
Native export preserves the caller's output on `err`. Helpers must preserve
their own intermediate failure semantics. Prefer compact idiomatic guards,
selects, direct destination updates and procedures rather than verbose copies.
