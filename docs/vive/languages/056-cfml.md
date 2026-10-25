# 56. CFML

## Identity and evidence

CFML family; Lucee as inspectable implementation. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.lucee.org/); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-011](../MASTER_PROS.md#pro-011): Template tags and script forms integrate common web and data operations in one application environment. Built-in services reduce boilerplate for conventional server pages.

## Disadvantage and root cause

[CON-016](../MASTER_CONS.md#con-016): Engine differences, implicit scopes, and dynamic template execution complicate portable reasoning. The application server supplies capabilities absent from the source text.


## Agent generation and repair

Agents need the exact engine and scope resolution rules. Tests should separate template output, query parameters, and application state. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Lucee and Adobe ColdFusion differ. The JVM/application server is part of deployment accounting. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt coherent domain packages. Defer tag syntax and implicit application scopes from the core. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-011, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
