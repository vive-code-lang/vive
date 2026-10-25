# 11. Swift

## Identity and evidence

Swift 6-era language guide; mature Apple-focused native platform. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0304-structured-concurrency.md); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.

Additional primary references: [Swift actor isolation and reentrancy](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0306-actors.md), [Swift ARC and strong reference cycles](https://raw.githubusercontent.com/swiftlang/swift-book/main/TSPL.docc/LanguageGuide/AutomaticReferenceCounting.md). Retrieval metadata is in [supporting-sources.json](../data/supporting-sources.json).

## Advantage and enabling mechanism

[PRO-044](../MASTER_PROS.md#pro-044): Async task groups and child-task relationships tie parallel work to a parent scope. Actor isolation and transfer restrictions make cross-task data access part of the programming model.

## Disadvantage and root cause

[CON-020](../MASTER_CONS.md#con-020): Actor reentrancy, suspension points, isolation annotations, and reference-count ownership interact. A serialized actor still needs an invariant that survives awaits; ARC does not automatically reclaim strong cycles.

## Further extracted mechanisms

- [CON-030](../MASTER_CONS.md#con-030): Actor-isolated operations can suspend; another operation may change actor state before execution resumes. Isolation does not preserve arbitrary pre-await invariants.
- [CON-009](../MASTER_CONS.md#con-009): ARC requires deliberate weak/unowned relationships to avoid strong reference cycles; deterministic counting does not reclaim every graph.


## Agent generation and repair

Agents need explicit actor boundaries and suspension-aware invariants. Test task cancellation and edits crossing isolation domains. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Native availability and SDK access differ by OS. Swift syntax does not grant Apple framework availability on all targets. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt scoped child tasks and isolation summaries. Avoid making platform SDK adoption a language guarantee. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 4 extracted mechanism records map to PRO-044, CON-020, CON-030, CON-009. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
