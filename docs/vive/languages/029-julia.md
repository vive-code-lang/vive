# 29. Julia

## Identity and evidence

Julia 1 family; scientific dynamic multiple dispatch. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.julialang.org/en/v1/manual/performance-tips/); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-040](../MASTER_PROS.md#pro-040): Concrete argument types allow specialization of high-level generic numerical code. Function barriers can concentrate dynamic decisions outside performance-critical inner loops.

## Disadvantage and root cause

[CON-037](../MASTER_CONS.md#con-037): Type instability and excessive specialization increase compilation work and allocations. First-call latency and warmed throughput are different measurements, especially for short-lived processes.


## Agent generation and repair

Agents should inspect inference and allocations rather than assume high-level code is optimized. Benchmark cold and warm executions separately. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

JIT/runtime facilities and package images contribute deployment footprint. Native compilation strategies have supported-subset constraints. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt selective specialization and inference reports. Defer a mandatory JIT for small command-line workloads. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-040, CON-037. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
