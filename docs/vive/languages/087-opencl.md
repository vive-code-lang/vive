# 87. OpenCL

## Identity and evidence

OpenCL C/API; heterogeneous compute standard, not an ordinary host language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://registry.khronos.org/OpenCL/specs/3.0-unified/html/OpenCL_C.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-008](../MASTER_PROS.md#pro-008): Work-item indexing, address spaces, and explicit barriers expose parallel kernel structure. This permits accelerator-oriented optimization without treating device execution as ordinary host code.

## Disadvantage and root cause

[CON-001](../MASTER_CONS.md#con-001): Device capabilities, memory transfer, synchronization, and optional features vary. A valid kernel can be slow or unsupported on another device, and divergent barriers can be invalid.


## Agent generation and repair

Agents need exact device feature manifests and memory-space types. Compare transfer-inclusive elapsed time and validate barrier behavior. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Drivers and device runtimes are deployment dependencies. Browser, server Wasm, and native CPU support are separate capabilities. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt typed device boundaries later. Defer accelerators from the first compiler and runtime. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-008, CON-001. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
