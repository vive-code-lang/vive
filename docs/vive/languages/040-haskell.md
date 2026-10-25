# 40. Haskell

## Identity and evidence

Haskell 2010 with GHC-specific features kept separate. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.haskell.org/onlinereport/haskell2010/); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-035](../MASTER_PROS.md#pro-035): Pure functions and algebraic data types support local equational reasoning. Explicit effectful interfaces distinguish a value computation from interaction with the outside world.

## Disadvantage and root cause

[CON-036](../MASTER_CONS.md#con-036): Lazy evaluation can retain unevaluated work and create space leaks. Predicting allocation and evaluation order requires strictness reasoning beyond the visual size of an expression.


## Agent generation and repair

Agents need explicit evaluation expectations and heap observations for streaming workloads. Static success alone does not establish bounded memory. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

GHC and other implementations have different native/Wasm and runtime capabilities. Purity itself does not mandate one execution backend. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt pure-by-default reasoning and explicit effects. Prefer strict evaluation for the first systems workload. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-035, CON-036. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
