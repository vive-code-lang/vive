# 28. Kotlin

## Identity and evidence

Kotlin language; JVM/Native/JS ecosystem. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://kotlinlang.org/docs/null-safety.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-027](../MASTER_PROS.md#pro-027): Nullable types make missing values visible at API boundaries. Safe access and smart casts reduce repetitive checks while preserving an explicit distinction between present and absent values.

## Disadvantage and root cause

[CON-004](../MASTER_CONS.md#con-004): Platform types and foreign Java code weaken the guarantees available from Kotlin-only types. Non-null assertions and initialization rules still require care.


## Agent generation and repair

Agents need foreign nullability and smart-cast stability in API summaries. Count failed interop assumptions separately from ordinary syntax mistakes. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

JVM, Native, JS, and Wasm use different libraries and host contracts. Multiplatform source sharing is not identical capability sharing. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit options and local flow refinement. Reject unchecked non-null assertions outside audited boundaries. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-027, CON-004. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
