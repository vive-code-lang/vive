# 49. Solidity

## Identity and evidence

Solidity; Ethereum contract language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.soliditylang.org/en/latest/security-considerations.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-005](../MASTER_PROS.md#pro-005): Gas-accounted execution makes computational cost externally visible and forces attention to bounded work. Explicit storage and transaction semantics support deterministic replicated execution.

## Disadvantage and root cause

[CON-030](../MASTER_CONS.md#con-030): External calls can reenter contracts and invalidate assumptions about state. Gas limits, transaction ordering, and irreversible state changes make small semantic mistakes consequential.


## Agent generation and repair

Agents must test adversarial call order and resource exhaustion. A familiar C-like surface should not imply ordinary process semantics. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

EVM execution includes chain/runtime cost. Native binary and Wasm size are not direct equivalents to contract bytecode size. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt work budgets and explicit external-call effects. Defer chain semantics to a domain library or distinct target. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-005, CON-030. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
