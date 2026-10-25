# 3. Python

## Identity and evidence

Python 3; mature dynamic scripting and scientific ecosystem. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.python.org/3/reference/datamodel.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.

Additional primary references: [CPython extension boundary](https://docs.python.org/3/extending/extending.html). Retrieval metadata is in [supporting-sources.json](../data/supporting-sources.json).

## Advantage and enabling mechanism

[PRO-023](../MASTER_PROS.md#pro-023): Dynamic objects, interactive execution, and extension modules allow rapid composition of established scientific and automation libraries. The ecosystem can save far more implementation work than compact syntax alone.

## Disadvantage and root cause

[CON-013](../MASTER_CONS.md#con-013): Many attribute, shape, and type mistakes surface only at execution. Object indirection and interpreter dispatch affect scalar workloads; fast extension kernels do not establish interpreter-level native throughput.

## Further extracted mechanisms

- [CON-004](../MASTER_CONS.md#con-004): Native extensions execute outside Python-level value guarantees; a managed object model does not validate a foreign buffer or ownership annotation.


## Agent generation and repair

Model familiarity is a strong baseline hypothesis. Measure invalid APIs and semantic errors independently from initial parse success; include the cost of teaching a new library. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

CPython and native extensions bring deployment dependencies. Browser embedding and alternative interpreters change compatibility and footprint. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt a fast observe/edit loop and selective library summaries. Keep dynamic evaluation outside the initial static core. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 3 extracted mechanism records map to PRO-023, CON-013, CON-004. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
