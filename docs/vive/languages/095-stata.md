# 95. Stata

## Identity and evidence

Stata; statistical language and proprietary environment. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.stata.com/manuals/u.pdf); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-047](../MASTER_PROS.md#pro-047): Command scripts and integrated data/statistical procedures support repeatable analysis and immediate inspection. Dataset-centric operations reduce ingestion and reporting scaffolding.

## Disadvantage and root cause

[CON-016](../MASTER_CONS.md#con-016): Version, licensed commands, external packages, and session state affect reproducibility. Statistical intent still requires validation beyond successfully running a script.


## Agent generation and repair

Agents should record version, seed, dataset hashes, and command dependencies. Use independent expected results for small analytical examples. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

The Stata host and packages are dependencies. Standalone native/Wasm size comparison is not applicable without equivalent capabilities. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt experiment manifests and data provenance. Defer reproducing a proprietary analysis environment. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-047, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
