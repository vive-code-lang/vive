# Vive Surface scalar primer

Return one complete source file and no explanation. Implement the requested
contract as public `solve`, using only this bounded scalar subset. Parameter
order is the order in the task. Refusal is a trap, not a returned zero.

```text
module sample;
domain Small = 0..7;
domain Large = 0..14;
double(n: Small) -> Large { return Large(n) * 2; }
pub solve(n: Small) -> Large { return double(n); }
```

The module declaration and semicolons are required. Domains are inclusive,
nonnegative and at most 4294967295. `Bool` is built in, with `true`/`false`.
Public parameter/result types must be explicit. Private functions use the same
form without `pub`; acyclic calls may be nested. Private parameter types and
local types may be inferred from all uses; return types remain explicit.

Expressions: decimal literals, variables, function calls, domain conversions
`Domain(expr)`, parentheses, `+ - *`, `== != < <= > >=`, `!`, `&&`, `||`.
Boolean operators short-circuit. Arithmetic operands and result have one exact
nominal domain; different domain names require an explicit conversion.
Literals and unannotated locals infer their domain from use, not their initial
literal value alone. Arithmetic traps if its intermediate result leaves that
domain; subtraction never silently wraps. Conversion traps if the value is
outside the target range. Division and remainder are not implemented in this
Surface subset, even though the lexer recognizes `/` and `%`.

Statements: `x := expr;` declares an inferred mutable local; `x: Domain := expr;`
declares one explicitly; `x = expr;` assigns it. Use `return expr;`,
`if condition { statements } else { statements }`, and
`while condition { statements }`. Conditions are Bool. Both branches need not
return when a later return handles fallthrough. Every function exit needs a
result. `break;` and `continue;` work inside loops. There is no implicit
last-expression return, recursion, ternary
expression, standard-library import or general integer type in this subset.

The exporter validates all public arguments against their domains (Bool 0..1),
checks every arithmetic operation and result, and preserves the caller's output
on trap. No manual input guards or cleanup are needed for these scalar tasks.
Use the requested domain bounds even when a particular output uses less range.
Prefer compact idiomatic source; do not weaken bounds to save tokens.
