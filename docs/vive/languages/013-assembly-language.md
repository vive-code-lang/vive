# 13. Assembly language

## Identity and evidence

Assembly language family; GNU assembler used as concrete reference. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://sourceware.org/binutils/docs/as/); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-021](../MASTER_PROS.md#pro-021): Instruction and section control permit targeted size and latency optimization, explicit calling sequences, and freestanding startup routines. These benefits apply where architecture-specific knowledge justifies the maintenance cost.

## Disadvantage and root cause

[CON-039](../MASTER_CONS.md#con-039): Register, calling-convention, instruction-set, and relocation assumptions tightly couple source to a target. Type, bounds, and resource safety are primarily external proof obligations.


## Agent generation and repair

Agents need exact ISA and ABI context; superficially plausible assembly can corrupt state. Use independent differential tests and disassembly inspection. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Assembly is a family, not one portable language. A Wasm instruction stream has a different machine model from x86-64 or ARM64. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit layout controls behind unsafe interfaces. Defer inline assembly beyond the first portable subset. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-021, CON-039. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
