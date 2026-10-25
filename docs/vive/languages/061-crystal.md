# 61. Crystal

## Identity and evidence

Crystal 1 family; statically compiled Ruby-like language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://crystal-lang.org/reference/latest/syntax_and_semantics/type_inference.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-017](../MASTER_PROS.md#pro-017): Type inference over familiar expression syntax can reduce annotation volume while rejecting inconsistent operations before execution. Native code generation can retain ergonomic high-level source.

## Disadvantage and root cause

[CON-015](../MASTER_CONS.md#con-015): Inference across program structure creates dependencies that can enlarge invalidation and make missing context expensive. Native compilation does not remove GC or generic-instantiation costs.

## Further extracted mechanisms

- [CON-031](../MASTER_CONS.md#con-031): Native code generation does not by itself eliminate the collection/runtime support used by a high-level implementation.


## Agent generation and repair

Measure API-local checking and inferred-type visibility during multi-file edits. A concise source can demand large whole-program context. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Native compiler and runtime support are implementation properties. Exact Wasm and cross-target library coverage need separate validation. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt local inference and readable inferred types. Prefer declared public interfaces over unbounded global inference. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 3 extracted mechanism records map to PRO-017, CON-015, CON-031. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
