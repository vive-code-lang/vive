# Surface resource client primer

Return only one complete `.vive` client. The harness supplies `bag.vive`; import
it as `b`. Do not redefine it or implement a substitute vector. Begin with
`module client; import bag as b;`. Declare the task's named sum and public
function, with the exact argument order and explicit public input/result types.
Every domain or sum reachable from that public signature must be declared `pub`
or imported from the public library; use `pub sum Report { ... }`, not a private
`sum Report`. Private body-only domains and sums need no `pub`.
The complete library source accompanies this primer.

Domains use inclusive nonnegative bounds: `pub domain Total = 0..1071;`. Arithmetic
`+ - *` checks its exact nominal domain; different domains need a conversion
such as `Total(item)`. Conversions trap outside their bounds. The exporter checks
public domains and Bool 0..1 before the body. `Bool`, `true` and `false` are built
in. Comparison and `&&`, `||`, `!` produce Bool; logical operators short-circuit.
Do not widen required domains or use division/remainder, which are unsupported.

`x := expression;` introduces an inferred mutable local; `x:Type := expression;`
is explicit. Assignment is `x = expression;`. Use `if condition { ... } else
{ ... }`, `while condition { ... }`, `break;`, `continue;`, `return expression;`.
Statements end in semicolons; braces delimit bodies. No implicit final expression
or ternary expression is supported. Inference uses all constraints, not only the
initial literal. An empty match arm is `{}`.

`pub sum Answer { Got(b.Item), Missing }` introduces named closed variants; construct
them as `Got(value)` or `Missing()`. Use the task's exact variant order and fields.
`Result[A,B]` has `Ok(A)` and `Err(B)`; match calls or saved results:

```text
match operation(arguments) {
    Ok(value) => { statements }
    Err(reason) => { statements }
}
```

Use `_` for an unused matched payload. A local can hold a copyable complete
outcome: `observed := helper(arguments); return observed;`. Both branches must
terminate or join consistently. `match` is a statement, not an expression. Tags
are not scalar flags; do not cast a sum to an integer. ABI inactive words are
automatically zeroed.

Successful `b.acquire(capacity)` introduces a unique owner in its `Ok` arm.
`b.push(owner,item)` and `b.pop(owner)` retain it on both ordinary exits.
`b.release(owner)` consumes it on both. Every ordinary exit must explicitly
consume each acquired owner exactly once. There is no copy/cast construction or
second release. A modeled trap with a live owner invokes the declared terminal
once and publishes no output. Failed acquisition creates no owner.

Private helpers may return a copyable sum and retain one explicit owner:
`helper(edit owner:b.Numbers, item:b.Item) -> Answer { ... }`. Do not infer that
owner's type or access mode; do not consume it, return it or acquire another in
such a helper. Ordinary scalar private parameters may infer. Acyclic helpers
and local outcomes are supported; recursion, resource-valued locals, exceptions,
`try`, implicit ordinary scope cleanup, borrowing and async are not.

Imported resource functions appear in the source API but cannot be native entry
points. Export only the requested closed-valued client function. Private library
implementation facts do not grant permission to redeclare raw Core bindings.
Prefer compact correct code; keep the required ordinary errors and real effects.
