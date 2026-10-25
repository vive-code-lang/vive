# 86. Occam

## Identity and evidence

occam 2/2.1 family; CSP/transputer heritage. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.wotug.org/occam/documentation/oc21refman.pdf); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-044](../MASTER_PROS.md#pro-044): Parallel composition and synchronous channel communication make process structure explicit. Restrictions on shared state can make concurrent reasoning tractable at language level.

## Disadvantage and root cause

[CON-010](../MASTER_CONS.md#con-010): Synchronous rendezvous can deadlock when communication cycles lack a matching operation. Structured process syntax alone does not prove liveness or bound all runtime waiting.


## Agent generation and repair

Agents need channel protocols and cancellation behavior. Validate blocked sends and mismatched receive order with bounded model exploration. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Historical implementations and hardware associations differ from current native/Wasm needs. The reviewed formal material is not a current deployment guarantee. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt structured parallel composition and explicit channels. Defer full session-type or deadlock proofs until justified. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-044, CON-010. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
