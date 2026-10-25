# 50. PowerShell

## Identity and evidence

PowerShell 7 family; object-based automation. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://learn.microsoft.com/en-us/powershell/module/microsoft.powershell.core/about/about_pipelines); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-028](../MASTER_PROS.md#pro-028): Pipelines pass structured objects instead of relying only on reparsing text. Discoverable commands and parameter metadata support composable operational scripts.

## Disadvantage and root cause

[CON-016](../MASTER_CONS.md#con-016): Command availability, object types, remoting, and platform modules affect behavior. Object pipelines still require explicit error and partial-success handling.


## Agent generation and repair

Agents can retrieve parameter schemas and avoid string parsing. Measure invalid command assumptions and cross-platform module mismatches. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

PowerShell and .NET are deployment dependencies; native external commands retain their own platform behavior. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt typed pipeline APIs and structured errors. Defer a mandatory shell or .NET host. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-028, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
