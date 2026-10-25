# 94. SPARK

## Identity and evidence

SPARK 2014/2022 ecosystem; restricted Ada plus proof tools. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.adacore.com/spark2014-docs/html/ug/en/introduction.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-033](../MASTER_PROS.md#pro-033): Contracts, flow analysis, and proof obligations can establish absence of selected runtime errors under stated assumptions. Restricting the language makes stronger automated reasoning feasible.

## Disadvantage and root cause

[CON-027](../MASTER_CONS.md#con-027): Proof effort, annotations, solver limits, and trusted assumptions have real engineering costs. Verified properties do not automatically include external protocol completion or all library behavior.

## Further extracted mechanisms

- [PRO-007](../MASTER_PROS.md#pro-007): Explicit contracts define the property that analysis is meant to establish; correctness claims must retain the assumptions and contract scope.


## Agent generation and repair

Agents can use proof failures as structured feedback but must not weaken the specification or add unjustified assumptions. Track proof-edit cost. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Proof tools run at build time; target support follows compiler/runtime and verified-subset constraints. Proof is not a deployment runtime. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt optional proof-oriented contracts and a small trusted core. Defer universal full-program verification. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 3 extracted mechanism records map to PRO-033, CON-027, PRO-007. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
