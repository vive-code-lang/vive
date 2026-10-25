# 52. Algol

## Identity and evidence

Algol family; ALGOL 60 revised report as baseline. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.masswerk.at/algol60/report.htm); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-022](../MASTER_PROS.md#pro-022): Block structure and lexical naming provide a disciplined way to compose programs and reason about local variables. This is a foundational mechanism for scope-based diagnostics.

## Disadvantage and root cause

[CON-017](../MASTER_CONS.md#con-017): Call-by-name can evaluate an argument in non-obvious contexts and repeatedly perform work. Family variants differ, so generalizing ALGOL 60 behavior to all Algol descendants is unsound.


## Agent generation and repair

Agents need explicit argument evaluation rules. A familiar block shape is useful only if calls have predictable evaluation and mutation behavior. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

This is historical semantics evidence, not a claim about a supported modern cross-platform toolchain. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adopt lexical scope; reject implicit call-by-name for ordinary functions. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-022, CON-017. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
