# 43. TypeScript

## Identity and evidence

TypeScript; structural static checker over JavaScript. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.typescriptlang.org/docs/handbook/type-compatibility.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.

Additional primary references: [TypeScript declaration-file API summaries](https://www.typescriptlang.org/docs/handbook/declaration-files/introduction.html). Retrieval metadata is in [supporting-sources.json](../data/supporting-sources.json).

## Advantage and enabling mechanism

[PRO-026](../MASTER_PROS.md#pro-026): Structural typing and type erasure support checking existing JavaScript libraries without changing the runtime representation. Declaration files can summarize large APIs for local editing.

## Disadvantage and root cause

[CON-043](../MASTER_CONS.md#con-043): The compatibility rules intentionally allow some unsound assignments, and types are erased. Type assertions or unvalidated external input can satisfy checking while runtime values violate expectations.

## Further extracted mechanisms

- [PRO-018](../MASTER_PROS.md#pro-018): Declaration files expose typed callable surfaces independently of JavaScript implementation bodies, useful for selective API retrieval.


## Agent generation and repair

Agents should distinguish declarations from runtime validators. Evaluate with independent behavior tests and count the cost of loading declaration context. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Targets JavaScript hosts; emitted source size excludes the engine. Wasm support requires additional languages or toolchains. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt API summary files and structural records. Require explicit validation at foreign boundaries. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 3 extracted mechanism records map to PRO-026, CON-043, PRO-018. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
