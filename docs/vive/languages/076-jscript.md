# 76. JScript

## Identity and evidence

JScript; Microsoft ECMAScript dialect, JScript.NET separate. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://learn.microsoft.com/en-us/openspecs/ie_standards/ms-es3/8aea05e3-8c1e-4a9a-9614-31f71e679462); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-031](../MASTER_PROS.md#pro-031): A shared scripting surface across host automation and historical browser environments demonstrated the value of reusable language knowledge at multiple host boundaries.

## Disadvantage and root cause

[CON-021](../MASTER_CONS.md#con-021): Host objects and implementation deviations prevent assuming exact modern ECMAScript behavior. Historical dialect support is an external platform contract.


## Agent generation and repair

Agents must distinguish JScript, JavaScript, and JScript.NET. Resolve exact host APIs instead of translating by similar names. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

The Microsoft host is part of the deployment dependency. Current feature availability is not asserted from historical documentation. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit host profiles. Defer legacy dialect emulation. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-031, CON-021. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
