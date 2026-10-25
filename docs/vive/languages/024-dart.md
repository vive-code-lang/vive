# 24. Dart

## Identity and evidence

Dart 3 language; application language associated with Flutter. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://dart.dev/language/concurrency); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-020](../MASTER_PROS.md#pro-020): Isolates separate mutable heaps and communicate with messages, reducing accidental shared-memory races. AOT and development execution modes support distinct feedback and deployment needs.

## Disadvantage and root cause

[CON-041](../MASTER_CONS.md#con-041): Isolate messaging and data transfer can add copying, scheduling, and API overhead. Shared external resources and host integration are not automatically safe just because managed heaps are separated.

## Further extracted mechanisms

- [CON-016](../MASTER_CONS.md#con-016): Dart isolate capabilities differ on web and native hosts; the host API and compiler path must be included in the capability profile.


## Agent generation and repair

Agents must distinguish async event-loop work from isolate CPU parallelism. Summaries should state transfer and cancellation behavior. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Native, JavaScript, and Wasm compilation have host and library constraints. Flutter is a framework, not part of every Dart program. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit transfer semantics and consistent dev/release behavior. Defer a required UI runtime. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 3 extracted mechanism records map to PRO-020, CON-041, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
