# 45. ActionScript

## Identity and evidence

ActionScript 3 / AVM2; distinguish Apache Royale from discontinued Flash Player. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://airsdk.dev/reference/actionscript/3.0/flash/events/EventDispatcher.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-031](../MASTER_PROS.md#pro-031): A typed event-driven multimedia API provided a unified authoring surface for interactive applications. The transferable benefit is coherent host API design and an observable event model.

## Disadvantage and root cause

[CON-021](../MASTER_CONS.md#con-021): Application longevity depends on the host runtime and its distribution. Reusing the language name does not restore browser plugin availability or identical APIs.


## Agent generation and repair

Agents must preserve event subscriptions and disposal when migrating applications. Test behavior rather than mechanically translating syntax. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

AIR and transpiler routes are separate from historical Flash browser deployment. Host lifecycle is a first-class risk. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit event subscriptions with owned lifetimes. Defer multimedia runtime compatibility. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-031, CON-021. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
