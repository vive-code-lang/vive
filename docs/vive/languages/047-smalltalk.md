# 47. Smalltalk

## Identity and evidence

Smalltalk family; Pharo used as contemporary example. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://books.pharo.org/); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-047](../MASTER_PROS.md#pro-047): An integrated image, inspector, and debugger shorten the loop from observing an object to modifying its behavior. Live state can make failures concrete and navigable.

## Disadvantage and root cause

[CON-003](../MASTER_CONS.md#con-003): Image state and dynamic method changes can make reproducibility depend on more than checked-in source. Reconstructing a clean build needs explicit environment capture.


## Agent generation and repair

Agents benefit from bounded object inspection, but must record changes as deterministic source edits rather than untracked image mutations. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

VM and image packaging are part of deployment. Smalltalk is a family, not one footprint or portability contract. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt inspectable execution state and restartable debugging. Require reproducible source-based builds. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-047, CON-003. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
