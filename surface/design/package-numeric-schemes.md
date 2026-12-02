# Numeric definitions across package artifacts

A package can export a pure, self-contained Source definition with one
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

Downstream wrappers demand ordinary fully resolved instances for their own
nominal domains. Instances need consumer package identity in physical names and
must be emitted in actual local source units. Their declaring scheme identity
remains canonical. Separately packed consumers must link without duplicate
instance symbols. Original schemes have no direct native entry.

Existing module semantic dependency observations include required definition
bytes. A body-only max/min change must invalidate demanded instances while
preserving its public header; optional summaries never substitute for this
freshness dependency. Reuse the incumbent cache identity mechanism.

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

For example, `return 7` requires the domain to contain 7. In `return x + 7`,
the literal need only fit the carrier. Nonliteral negation requires a negative
lower bound, a counted loop requires a zero lower bound, and wrapping arithmetic
requires the entire unsigned word range.

Pinning a [package contract](../../core/design/packages.md) lets a body change
weaken these requirements. A stronger requirement fails even without a current
caller. [`NumericRequirements.weakening`](../../core/Vive/Surface/Elaboration/Numeric.lean)
proves that every ordered interval accepted by the pinned requirements remains
accepted when the comparison succeeds. It does not prove elaboration or
execution. Every requested specialization still checks the actual nominal
identity, domain bounds and carrier, and undergoes ordinary Core admission.
Runtime guards can still refuse a value outside its domain.

The [original packet](../tests/inference/package-numeric-schemes/README.md)
and [qualification](../tests/inference/package-numeric-schemes/QUALIFIED.md)
record earlier transport and archive experiments. The
[package tests](../tests/component/test_package_numeric_schemes.py)
exercise changes to open requirements and specialization without producer source.
