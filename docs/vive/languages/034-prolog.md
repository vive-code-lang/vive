# 34. Prolog

## Identity and evidence

Prolog family; SWI-Prolog as concrete runtime. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.swi-prolog.org/pldoc/man?section=quickstart); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-010](../MASTER_PROS.md#pro-010): Relations, unification, and search express constraint-like queries without manually enumerating every control step. This is useful for symbolic reasoning and rule exploration.

## Disadvantage and root cause

[CON-033](../MASTER_CONS.md#con-033): Goal order, backtracking, cuts, and termination affect both semantics and work. A declarative-looking program can search indefinitely or retain excessive alternatives.


## Agent generation and repair

Agents need bounded search, observable choice points, and expected termination conditions. Treat plausible answers as insufficient without completeness tests. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

The search engine and foreign libraries are runtime dependencies. Wasm ports need separately declared host capabilities. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt solver-backed tools as optional packages. Defer implicit unbounded search from ordinary function execution. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-010, CON-033. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
