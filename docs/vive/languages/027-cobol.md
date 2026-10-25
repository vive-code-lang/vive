# 27. COBOL

## Identity and evidence

COBOL family; GnuCOBOL manual as inspectable implementation. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://gnucobol.sourceforge.io/HTML/gnucobpg.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-038](../MASTER_PROS.md#pro-038): Record descriptions and decimal-oriented data representations express business data constraints explicitly. Stable layouts and established file processing can preserve long-lived interoperability.

## Disadvantage and root cause

[CON-021](../MASTER_CONS.md#con-021): Dialect differences, environment-specific file conventions, and verbose structural changes complicate modernization. Decimal and record semantics cannot be replaced by binary floats without changing behavior.


## Agent generation and repair

Agents should compare exact decimal and record results and include schema context. Source verbosity is a cost only when it raises complete task effort. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Mainframe implementations and GnuCOBOL differ. Native compilation through C does not make every vendor runtime portable. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt exact decimal types and explicit serialized schemas. Defer broad legacy dialect compatibility. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-038, CON-021. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
