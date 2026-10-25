# 77. LabVIEW

## Identity and evidence

LabVIEW G; graphical dataflow language and NI environment. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.ni.com/docs/en-US/bundle/labview/page/block-diagram-data-flow.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-009](../MASTER_PROS.md#pro-009): Node dependencies expose when computations can run and how values flow. This can make independent work apparent without manually writing threads.

## Disadvantage and root cause

[CON-044](../MASTER_CONS.md#con-044): Graphical source, hidden device state, and scheduling interactions complicate text diffs and agent context. Dataflow readiness does not prove deterministic external I/O ordering.


## Agent generation and repair

Use machine-readable graph summaries and explicit effect edges. Compare structural edits with text source on multi-file maintenance. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

NI runtime, device drivers, and supported targets constrain delivery. The graph alone is not a complete deployment artifact. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt dependency DAG scheduling and effect edges. Defer a graphical IDE and driver ecosystem. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-009, CON-044. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
