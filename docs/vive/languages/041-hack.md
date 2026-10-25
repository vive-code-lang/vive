# 41. Hack

## Identity and evidence

Hack/HHVM; PHP-related but distinct language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.hhvm.com/hack/getting-started/tools/); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-026](../MASTER_PROS.md#pro-026): A static type system over a familiar application-language surface supports incrementally strengthening large codebases. Type aliases and structured collections improve API contracts.

## Disadvantage and root cause

[CON-016](../MASTER_CONS.md#con-016): HHVM and Hack library compatibility define deployment. Migration history does not imply arbitrary modern PHP code remains interchangeable or that all dynamic behavior is statically proven.


## Agent generation and repair

Agents need the actual checker mode and Hack APIs. Familiar syntax can cause incorrect PHP-library assumptions. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

HHVM is a runtime dependency. Native small-binary and browser Wasm claims require a separate demonstrated implementation. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt checked migration boundaries. Defer HHVM dependence and unsupported PHP compatibility claims. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-026, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
