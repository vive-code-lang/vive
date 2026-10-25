# 55. Carbon

## Identity and evidence

Carbon; experimental C++ successor research project. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://github.com/carbon-language/carbon-lang); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-026](../MASTER_PROS.md#pro-026): A design centered on C++ interoperability addresses migration cost directly rather than assuming complete rewrites. The lesson is to plan adoption boundaries before expanding language surface.

## Disadvantage and root cause

[CON-023](../MASTER_CONS.md#con-023): Project goals are not delivered memory-safety or toolchain guarantees. Experimental design evolution and C++ compatibility impose ongoing semantic and implementation risk.


## Agent generation and repair

Agents must receive a pinned language/toolchain snapshot. Familiar-looking syntax is not permission to invent unsupported features. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

No production target matrix or performance superiority is inferred from project aspirations. These require actual compiler tests. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit migration strategy. Defer depending on Carbon as a production backend. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-026, CON-023. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
