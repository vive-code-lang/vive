# Public numeric schemes across source modules

Give a public value function a type parameter when callers choose the
numeric domain for a pure operation. The library supplies one source definition. A
client can use its own private domain inside a concrete wrapper. In the
standard ordering module, `max` returns the caller's domain and `less`
returns a Boolean. [Ordering module](../std/order.vive) · [Scheme rule](../spec/SPEC.md#s-infer-003) · [Predicate results](../spec/SPEC.md#s-infer-007)

```vive
pub max[T](a b:T)->T => if a>b then a else b;
pub last[T](x:T)->Bool => x == T.max;
```

`T.min` and `T.max` name the inclusive limits of each caller's domain.
For example, `last` returns true at 7 for the domain `2..7` and at −2
for `-9..-2`.

A library can export the scheme before any client requests an instance.
The compiler checks its header, lexical references, visibility and purity.
Fixed scalar types in the public header must be visible. A client call
triggers checking of the closed body at the exact nominal argument. Two
imports of the same definition retain its canonical identity. A changed body
requires checking the affected instances even with an identical header.
[Declaration checks](../../core/Vive/Surface/Elaboration/Templates.lean) · [Instance selection](private-domain-generics.md)

Use a concrete wrapper as a native entry. For a client consuming a package
archive, the exported scheme must also fit the self-contained package
profile. The archive includes the authored definition so the consumer can
check its own instances. [Package transport](package-numeric-schemes.md)

## Literal requirements are contextual

For `Positive = 2..9`, returning the literal 1 would violate the result
domain. In `return n+1`, 1 is an arithmetic operand. It needs to fit the
carrier, and the result must fit `Positive`. The original probes distinguished
these cases, correcting an early forecast that `n+1` would fail admission.
[Constant checking](../../core/Vive/Surface/Elaboration/Constants.lean) · [Open domain requirements](package-numeric-schemes.md#checking-the-open-body)

The public import tests compare independent clients and concrete controls,
covering visibility, distinct domains with equal bounds, instance errors
and changes to dependencies. The qualification identifies the tools and
the scope of each run. [Original contract](../tests/inference/public-numeric-schemes/CONTRACT.md) · [Recorded qualification](../tests/inference/public-numeric-schemes/QUALIFIED.md)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/public-numeric-schemes.md)
