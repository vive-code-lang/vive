# Closed scalar auxiliary parameters in private numeric templates

A numeric template can take both a domain-dependent argument and a fixed
scalar parameter. Only positions declared with the binder `T` share its
per-call type. Fixed positions keep the declared `Bool` or numeric domain
across all instances. [Numeric scheme rule](../spec/SPEC.md#s-infer-003) · [Template header checks](../../core/Vive/Surface/Elaboration/Templates.lean)

```vive
choose[T](condition:Bool,a:T,b:T)->T {
  if condition { return a; }
  return b;
}
adjust[T](value:T,extra:Count)->T { return value+T(extra); }
inferred(flag)->Byte { return choose(flag,17,33); }
```

In `inferred`, the result type `Byte` fixes `T` and supplies the domain for
17 and 33. The first parameter of `choose` fixes `flag` to `Bool` through
ordinary private-input inference. In `adjust`, `extra` always has type
`Count`. The explicit conversion checks that its value fits `T`, and the
sum must also fit the result domain. [Complete module](../tests/inference/private-numeric-generics/auxiliary/candidate.vive) · [Recorded checks](../tests/inference/private-numeric-generics/auxiliary/QUALIFIED.md)

If the return type is intrinsic `Bool`, the caller needs a numeric argument
that determines `T`. When transporting a scheme in a package archive, the
fixed parameter type is restricted to intrinsic `Bool`. A named domain such
as `Count` needs the source module that declares it.
[Predicate rule](../spec/SPEC.md#s-infer-007) · [Package auxiliary rule](../spec/SPEC.md#s-infer-006) · [Inference proof](inference-proof.md#solver-theorems)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/private-template-auxiliaries.md)
