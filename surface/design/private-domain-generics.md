# Specializing a private numeric helper

An ordinary private helper with omitted input types has one signature shared
by its callers. To use a single body at several nominal domains, declare a
numeric parameter such as `[T]` on a brace function. At each call, the
arguments and the expected result constrain a fresh `T`. [Numeric scheme rule](../spec/SPEC.md#s-infer-003) · [Complete example](../tests/inference/private-numeric-generics/candidate.vive)

```vive
max[T](a:T,b:T)->T {
  if a<b { return b; }
  return a;
}
pub run_count(a:Count,b:Count)->Count { return max(a,b); }
pub run_byte(a:Byte,b:Byte)->Byte { return max(a,b); }
pub run_twin(a:Twin,b:Twin)->Twin { return max(a,b); }
```

Here `Count` and `Twin` both span 0 through 2, yet their declarations are
distinct. These three wrappers request three instances. Passing a `Count` and
a `Twin` to the same call would give conflicting types for `T`. For
`max(0,0)`, a known result domain resolves the literals. Without one, give
an argument an explicit domain. [Conflicting arguments](../tests/inference/private-numeric-generics/mixed-actuals.vive) · [Fixed parameters beside `T`](private-template-auxiliaries.md)

## What the compiler reuses

The compiler collects the template and solves ordinary call constraints.
For each request it looks up the defining declaration and the resolved
domain. The first request creates a closed body, which goes through ordinary
type and constant checking. Further requests with the same key reuse that
body and record each call site. Evaluating a call still evaluates its own
arguments. A private template without a requested instance fails
`S_INFERENCE`. [Instance loop](../../core/Vive/Surface/Elaboration.lean) · [Public schemes](public-numeric-schemes.md)

Each instance must pass independently. A body returning a literal that fits
`Byte` may fail for `Count`, and a dynamic result remains subject to the
chosen domain's guards. When investigating a failure, check the instance
argument, the originating call site and the template's own source site.
[Per-instance literal case](../tests/inference/private-numeric-generics/per-instance-literal.vive) · [Recorded checks and original limits](../tests/inference/private-numeric-generics/QUALIFIED.md)

## Share integer arithmetic in logical functions

Use `Self` to require both operands and the result to have the same type.
The declaration loop checks the formula once for each listed type.

```vive
interface Delta
  fn subtract left right:Self -> :Self

static for T in [word i16]
  private fn sub_{T} [checked] left right:T -> :T = left - right
  impl Delta for T
    subtract = sub_{T}

fn difference<T> left right:T -> :T = Delta.subtract(..)?
```

With `i16` operands, subtracting 11 from 8 yields −3. With `word`
operands, it refuses. Use `-%` for wrapping subtraction.
Transparent aliases use their underlying type. List `word` and `u64` separately.
[Caller using record fields](../../core/tests/integration/integers/kernels.vive)

[Earlier design and implementation notes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/design/private-domain-generics.md)
