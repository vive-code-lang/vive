# 97. VHDL

## Identity and evidence

VHDL / IEEE 1076; hardware description language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://ghdl.github.io/ghdl/quick_start/simulation/hello/index.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-009](../MASTER_PROS.md#pro-009): Typed signals and concurrent processes express hardware dependencies and event-driven behavior explicitly. Separate entities and architectures support interface-oriented design.

## Disadvantage and root cause

[CON-012](../MASTER_CONS.md#con-012): Signal assignment timing and delta cycles differ from variable assignment in software. Synthesis support and device constraints determine implementability, not syntax validity alone.


## Agent generation and repair

Agents must distinguish signal and variable updates and run timing-aware tests. Port maps are interfaces that need independent validation. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

GHDL simulation evidence is implementation-specific, not the full IEEE normative standard. Hardware and simulation footprints are separate metrics. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit dependency edges and interface contracts. Defer hardware synthesis targets. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-009, CON-012. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
