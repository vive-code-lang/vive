# 96. SystemVerilog

## Identity and evidence

SystemVerilog / IEEE 1800; hardware design and verification language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://verilator.org/guide/latest/languages.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-007](../MASTER_PROS.md#pro-007): Assertions and explicit concurrent hardware processes describe temporal properties and verification behavior near the design. This offers lessons for protocol-state checks and independent test generation.

## Disadvantage and root cause

[CON-012](../MASTER_CONS.md#con-012): Simulation scheduling, four-state logic, synthesis subsets, and hardware timing differ from ordinary sequential software. A simulated design is not a verified synthesized circuit.


## Agent generation and repair

Agents need clock, reset, unknown-value, and scheduling semantics. Verify assertions against independent scenarios rather than merely compiling a testbench. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Simulation tools and synthesized hardware are distinct deployment products. Native executable size is not equivalent to circuit area. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt temporal assertions as optional testing tools. Defer HDL synthesis and hardware runtime semantics. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-007, CON-012. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
