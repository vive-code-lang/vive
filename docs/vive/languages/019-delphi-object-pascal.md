# 19. Delphi/Object Pascal

## Identity and evidence

Delphi/Object Pascal; Embarcadero dialect, not all Pascal. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docwiki.embarcadero.com/RADStudio/Athens/en/Procedures_and_Functions_(Delphi)); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **medium**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established. Direct retrieval was blocked or incomplete. Web evidence: Routine declarations, typed parameters, return types, forward/interface declarations reviewed.



## Advantage and enabling mechanism

[PRO-018](../MASTER_PROS.md#pro-018): Unit and routine declarations describe stable callable boundaries, while native compilation and established component libraries support rapid application development. Interface/implementation separation is transferable beyond the IDE.

## Disadvantage and root cause

[CON-016](../MASTER_CONS.md#con-016): Component framework and compiler availability constrain cross-target behavior. Manual object lifetimes and framework conventions still matter despite high-level UI abstractions.


## Agent generation and repair

Explicit unit contracts support API-focused edits. Agents must preserve event handlers and resource ownership when regenerating visual components. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Delphi target support depends on edition, SDK, and framework; it is not a universal Pascal guarantee. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt declared module interfaces. Defer recreating a full RAD component environment. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-018, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
