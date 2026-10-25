# 17. Objective-C

## Identity and evidence

Objective-C; Clang/Apple runtime dialect. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://clang.llvm.org/docs/AutomaticReferenceCounting.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-019](../MASTER_PROS.md#pro-019): Object messaging combined with C interoperability supports incremental adoption of existing native libraries. ARC inserts retain/release operations based on language ownership conventions.

## Disadvantage and root cause

[CON-009](../MASTER_CONS.md#con-009): Reference counting does not automatically collect strong cycles, and dynamic message dispatch retains runtime metadata. C interoperability also exposes unchecked memory and ABI assumptions.


## Agent generation and repair

Agents need ownership conventions for foreign calls and weak references. Compiler-inserted release does not prove a protocol resource was closed. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Runtime and framework availability are platform constraints; compiling syntax is insufficient to port an application. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit foreign ownership annotations. Defer open-ended dynamic message dispatch from compact kernels. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-019, CON-009. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
