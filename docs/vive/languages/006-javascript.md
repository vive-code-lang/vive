# 6. JavaScript

## Identity and evidence

ECMAScript/JavaScript; mature browser and server language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://tc39.es/ecma262/); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-031](../MASTER_PROS.md#pro-031): Standardized browser execution and first-class functions enable immediate interactive delivery. Promise jobs provide a common async sequencing model without requiring a distinct native executable for each web application.

## Disadvantage and root cause

[CON-006](../MASTER_CONS.md#con-006): Implicit conversions and dynamic property lookup can accept unintended programs. A single event loop does not provide CPU parallelism; worker communication and host APIs add separate semantics.

## Further extracted mechanisms

- [CON-030](../MASTER_CONS.md#con-030): Promise and host callback sequencing can observe state after a suspension or callback; code must maintain invariants across those boundaries.


## Agent generation and repair

Agents benefit from familiar APIs but can confuse Promise ordering, missing awaits, and coercions. Tests must exercise asynchronous failure paths. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Browsers provide the VM. Server engines are additional deployment dependencies; Wasm integration requires an explicit host boundary. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt predictable async composition and host interop. Reject implicit coercion in the proposed core. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 3 extracted mechanism records map to PRO-031, CON-006, CON-030. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
