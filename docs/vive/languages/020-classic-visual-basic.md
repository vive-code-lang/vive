# 20. Classic Visual Basic

## Identity and evidence

Classic Visual Basic 6; separate from VB.NET. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://learn.microsoft.com/en-us/previous-versions/visualstudio/visual-basic-6/visual-basic-6.0-documentation); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-047](../MASTER_PROS.md#pro-047): Visual event wiring and COM component reuse lower the amount of hand-written application scaffolding for business desktop software. The lesson is the value of integrated feedback and reusable components.

## Disadvantage and root cause

[CON-021](../MASTER_CONS.md#con-021): Legacy runtime, tooling, and Windows component assumptions constrain maintenance and target reach. Preserving existing software is a different objective from choosing a new portable runtime.


## Agent generation and repair

Agents need form metadata and event bindings as part of the source graph. A text-only rewrite can silently drop behavior. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Classic VB is a legacy Windows environment, not the .NET runtime discussed under entry 14. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt behavior-preserving UI metadata and migrations. Reject its platform model as the portability foundation. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-047, CON-021. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
