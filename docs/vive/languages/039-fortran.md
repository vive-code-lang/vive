# 39. Fortran

## Identity and evidence

Fortran family; modern Fortran as documented by GNU. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://gcc.gnu.org/onlinedocs/gfortran/); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-004](../MASTER_PROS.md#pro-004): Array operations, numerical kinds, and compiler-visible independence support optimized numerical kernels. Explicit scientific data modeling can reduce index manipulation and enable vectorization.

## Disadvantage and root cause

[CON-002](../MASTER_CONS.md#con-002): Optimization depends on valid aliasing and contiguity assumptions. Legacy interfaces, compiler support differences, and mixed-language array layouts complicate safe reuse.


## Agent generation and repair

Agents must state numeric kinds, array shape, and foreign layout. Validate floating-point tolerance and reproducibility independently from vectorization. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Native compiler coverage is broad but feature support varies. Wasm and accelerators require specific toolchains and runtime libraries. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit shaped arrays and independence contracts. Defer a full scientific runtime and automatic accelerator support. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-004, CON-002. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
