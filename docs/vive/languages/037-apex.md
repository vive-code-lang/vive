# 37. Apex

## Identity and evidence

Apex; Salesforce-hosted application language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://developer.salesforce.com/docs/platform/salesforce-app-limits-cheatsheet/guide/salesforce-app-limits-platform-apexgov.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **medium**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established. Direct retrieval was blocked or incomplete. Web evidence: Vendor statement of runtime governors and unhandleable limit exceptions reviewed through search.



## Advantage and enabling mechanism

[PRO-005](../MASTER_PROS.md#pro-005): Governor limits make shared-host work budgets explicit, encouraging bulk operations and bounded requests. Platform-integrated transaction and data access APIs reduce repeated infrastructure code.

## Disadvantage and root cause

[CON-016](../MASTER_CONS.md#con-016): Limits, service availability, schema, and vendor deployment govern execution. Satisfying a local type checker does not prove that a bulk workload fits its query or CPU budget.


## Agent generation and repair

Agents must test collections of records and report budget consumption. Single-record examples often conceal production limit failures. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Executes on Salesforce infrastructure rather than as a small native executable; host costs must remain visible. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit resource budgets and bulk API summaries. Defer Salesforce compatibility. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-005, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
