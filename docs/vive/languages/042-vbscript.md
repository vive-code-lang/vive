# 42. VBScript

## Identity and evidence

VBScript; legacy Windows scripting. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://learn.microsoft.com/en-us/previous-versions/windows/internet-explorer/ie-developer/scripting-articles/d1wf56tt(v=vs.84)); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-047](../MASTER_PROS.md#pro-047): Scripting access to host automation objects can replace repetitive operational steps with concise procedures. The useful lesson is a discoverable typed automation boundary.

## Disadvantage and root cause

[CON-021](../MASTER_CONS.md#con-021): Host objects, permissive dynamic behavior, and legacy Windows deployment constrain reach. The platform lifecycle is an external dependency that syntax cannot stabilize.


## Agent generation and repair

Agents should treat host automation as a capability, retrieve exact object APIs, and avoid assumptions based on browser JavaScript. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Availability is tied to the Windows host and its lifecycle. No claim is made about current default installation or browser support. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt capability-scoped automation libraries. Reject a legacy host as the foundation for broad deployment. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-047, CON-021. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
