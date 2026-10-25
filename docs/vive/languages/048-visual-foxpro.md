# 48. (Visual) FoxPro

## Identity and evidence

Visual FoxPro 9; data-centric Windows environment. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://learn.microsoft.com/en-us/previous-versions/visualstudio/foxpro/aa975599(v=vs.71)); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-046](../MASTER_PROS.md#pro-046): Integrated data tables, query facilities, and application tooling reduce the distance between business records and UI behavior. Data-aware operations avoid repeated database glue.

## Disadvantage and root cause

[CON-021](../MASTER_CONS.md#con-021): Legacy tooling and DBF/application conventions constrain maintenance and compatibility. A new implementation must preserve record and indexing behavior, not just procedural syntax.


## Agent generation and repair

Agents need form bindings and table schemas together. Use migration fixtures for encodings, nulls, deleted records, and indexes. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Visual FoxPro is an environment with platform-specific runtime dependencies. It is not a portable standalone SQL engine. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt schema-aware data tools. Defer DBF and legacy UI compatibility. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-046, CON-021. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
