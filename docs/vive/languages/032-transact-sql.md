# 32. Transact-SQL

## Identity and evidence

Transact-SQL; SQL Server dialect, Sybase variants separate. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://learn.microsoft.com/en-us/sql/t-sql/language-reference); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-046](../MASTER_PROS.md#pro-046): Stored procedures and transaction statements package data operations at the database boundary. Set operations and parameterized calls can reduce client orchestration work.

## Disadvantage and root cause

[CON-034](../MASTER_CONS.md#con-034): Isolation, implicit conversions, transaction nesting, and SQL dialect differences affect correctness. Error handling must account for transaction state after partial failure.


## Agent generation and repair

Agents need a concrete server version and rollback policy. Tests should include concurrency and failed statements within transactions. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Runs in a SQL Server-compatible host. Host footprint and state are part of deployment, even if procedure text is tiny. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit transaction outcomes. Defer vendor SQL syntax in the language core. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-046, CON-034. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
