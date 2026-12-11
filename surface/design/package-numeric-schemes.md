# Numeric definitions across package artifacts

Use a package archive when a client needs to specialize a public numeric
scheme after the producer's source tree is no longer available. The archive
carries the definition and the identity of its declaring module. The
consumer checks a concrete instance for each caller domain.
[Archive rule](../spec/SPEC.md#s-infer-005) · [Importing from source](public-numeric-schemes.md)

## Inspect the producer contract

After [building the tools](../../core/README.md#try-it), run this query from
the repository root.

```sh
./vive package contract surface/tests/inference/package-numeric-schemes/library --entry extrema.maximum
```

In the `extrema.maximum` row, `frame.checking` reads `per-closed-instance`.
Both parameters and the result have type `T`. The body compares and returns
its inputs, so the `numeric` field has `unsigned: false` and both bounds are
`null`. A body that returns a literal may impose a bound. [Library source](../tests/inference/package-numeric-schemes/library/source.vive) · [Interpreting numeric requirements](#checking-the-open-body)

## What crosses the package boundary

A package can export a pure, self-contained source definition with one
numeric binder. Each value parameter and the result use that binder or
intrinsic `Bool`. A binder named `Bool` still means a numeric domain.
A transported definition cannot call helpers, import a provider, or use an
owner or view. Private templates and Source-only public schemes keep their
separate admission rules.

The logical interface carries each required authored definition and canonical
declaring package/module identity. Definitions are semantic input, preserved even
when optional optimization summaries and concrete body publication are disabled.
The package can carry several definitions. Each one is parsed and checked
again when a consumer reads it from an archive.

The consumer checks each requested instance for the exact nominal domain.
Each calling source file gets a private worker, even when several files
use the same instance. The worker name includes the consumer's package identity so that separately
packed clients can link their own instances without symbol collisions.
The declaring scheme keeps its original identity. Use a concrete wrapper
as the native entry.

The consumer tracks the required definition as an input. If a producer
changes the comparison in `maximum` to compute the minimum, the header
stays identical but dependent instances must be rebuilt.

## Checking the open body

Package admission runs the ordinary Surface solver on an isolated definition.
A fresh nominal identity stands for the numeric binder, with no chosen domain.
This catches errors such as `return true` for a numeric result, even with
no callers. The solver and constant evaluator collect requirements on the
eventual domain `[lower, upper]`. Conflicting requirements are a declaration
error. `./vive package contract DIR` publishes them under `numeric`.

| Field | Requirement |
| --- | --- |
| `unsigned` | When true, `lower ≥ 0`. |
| `lowerAtMost` | When set, `lower` must be at most this integer. |
| `upperAtLeast` | When set, `upper` must be at least this integer. |
| `fixedWidth` | When true, the caller must select a built-in integer or the full unsigned word interval. |

For example, `return 7` requires the domain to contain 7. In `return x + 7`,
the literal need only fit the carrier. Nonliteral negation requires a negative
lower bound and a counted loop requires a zero lower bound. Scalar
wrapping requires `fixedWidth`. For `return x +% 1`, the caller's
integer width determines the modulus. Packed lanes still require the
entire unsigned word range. A pinned full-word requirement implies
`fixedWidth`.

The open body can read `T.min` or `T.max`. The checker folds that
bound when the caller supplies `T`. A fixed bound such as `u8.max`
imposes the same requirements as the literal 255. If this module
declares its own `u8`, the definition depends on a module type and
cannot travel as a self-contained scheme.

Pinning a [package contract](../../core/design/packages.md) lets a body change
weaken these requirements. A stronger requirement fails even without a current
caller. [`NumericRequirements.weakening`](../../core/Vive/Surface/Elaboration/NumericProof.lean)
proves that every legal numeric domain accepted by the pinned requirements
remains accepted when the comparison succeeds. For a fixed-width promise,
the comparison covers all eight representations. A new `return 0` admits
them all. A new `return 128` excludes `i8`.

The theorem concerns domain admission. Every requested specialization still checks the nominal
identity, domain bounds and carrier, and undergoes ordinary Core admission.
Runtime guards can still refuse a value outside its domain.

The [original packet](../tests/inference/package-numeric-schemes/README.md)
and [qualification](../tests/inference/package-numeric-schemes/QUALIFIED.md)
record earlier transport and archive experiments. The
[package tests](../tests/component/test_package_numeric_schemes.py)
exercise changes to open requirements and specialization without producer source.
