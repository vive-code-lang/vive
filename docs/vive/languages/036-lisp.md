# 36. Lisp

## Identity and evidence

Lisp family; Common Lisp/HyperSpec for concrete claims. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.lispworks.com/documentation/HyperSpec/Body/03_a.htm); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-025](../MASTER_PROS.md#pro-025): Code represented as structured forms enables powerful source transformations and interactive development. Generic functions and runtime inspection can support flexible domain tools.

## Disadvantage and root cause

[CON-007](../MASTER_CONS.md#con-007): Unrestricted macros and dynamic redefinition expand the semantic environment needed to understand a call. Generated code complicates cache invalidation and source-level diagnostics.


## Agent generation and repair

Agents benefit from structured source but need macro expansions and environment snapshots. A shorter DSL may demand more teaching context. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Common Lisp implementations differ in compilation and image delivery. Do not merge all Lisp dialect runtime properties. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt syntax-aware tooling and explicit compile-time stages. Defer unrestricted runtime redefinition. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-025, CON-007. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
