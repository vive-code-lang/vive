# 25. PL/SQL

## Identity and evidence

Oracle PL/SQL; procedural SQL dialect. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.oracle.com/en/database/oracle/oracle-database/26/lnpls/advantages-pl-sql.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-046](../MASTER_PROS.md#pro-046): Stored routines put procedural logic close to database state and can reduce repeated client round trips. Typed cursors and exception handling structure data-centric operations.

## Disadvantage and root cause

[CON-016](../MASTER_CONS.md#con-016): The database host supplies scheduling, storage, transaction semantics, and packages. Version-specific behavior and vendor APIs limit portability, while long routines can extend lock duration.


## Agent generation and repair

Agents need transaction boundaries and schema dependencies in context. Independent tests must include rollback and partial failure. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Deploys within Oracle Database rather than as a freestanding application; total footprint belongs to the host plus routine. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt typed transaction interfaces. Defer a stored-procedure runtime in the language core. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-046, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
