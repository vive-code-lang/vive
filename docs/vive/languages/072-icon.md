# 72. Icon

## Identity and evidence

Icon; goal-directed expression language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www2.cs.arizona.edu/icon/docs/ipd266.htm); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-042](../MASTER_PROS.md#pro-042): Generators and success/failure-directed evaluation compose search and sequence processing without explicit iterator bookkeeping in every expression.

## Disadvantage and root cause

[CON-033](../MASTER_CONS.md#con-033): Backtracking and expression failure can make work and control flow less visible. A concise expression may enumerate many alternatives or stop for reasons an unfamiliar editor misses.


## Agent generation and repair

Agents need bounded iteration, failure traces, and explicit consumption expectations. Compare generator APIs with ordinary iterator control. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Icon compiler/runtime choices are implementation-specific; no modern Wasm or size claim was measured. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit generators and iterators. Defer implicit backtracking for ordinary expressions. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-042, CON-033. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
