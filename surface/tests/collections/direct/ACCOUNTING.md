# Explicit-instance accounting

Freeze this counter before reading its results. Reuse the original vector
[accounting boundaries](../vector/ACCOUNTING.md): task-authored source and the
complete transitive source closure, counting whole files including comments
and unused declarations. The built-in `storage` profile is reported separately.

Surface's authored source is `candidate.surface.vive`, including every domain,
resource, binding and error/cleanup branch. Its explicit provider is
`core/std/owned_vector.vive`, counted in the complete closure even though the
selection occurs through `--core-library`. There is no task-specific adapter.
Compare both original handwritten Core clients, including the adapter for the
Core arm that uses it, and publish the stronger Core total at each boundary.

Require fresh successful replay of both Core controls against the same 32-case
oracle, plus qualified Surface execution. Check every counted file against its
own execution-qualified Git revision. Count with pinned tiktoken 0.12.0 and both
cl100k_base and o200k_base. Retain all per-file totals and exact source paths.

This visible development workload cannot establish the aggregate 2x minimum,
whole-agent costs, execution speed or deployment size. CLI/provider instructions,
retrieval, compiler output and repair work stay outside source counts equally;
they must be charged in a later model-driven workflow. The source provider flag
is recorded explicitly so its absence from the source file cannot hide that
workflow obligation. Preserve the earlier adapter study as historical evidence;
do not relabel old execution or compare changed libraries without qualification.
