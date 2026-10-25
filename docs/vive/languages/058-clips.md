# 58. CLIPS

## Identity and evidence

CLIPS 6 family; production-rule expert system. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.clipsrules.net/Documentation.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-010](../MASTER_PROS.md#pro-010): Facts and production rules separate matching conditions from actions. A rule engine can maintain a changing set of applicable decisions without hand-writing a dispatcher for every case.

## Disadvantage and root cause

[CON-033](../MASTER_CONS.md#con-033): Agenda ordering, rule interactions, and repeated firing affect behavior and work. Declarative rules still need termination, conflict-resolution, and observability policies.


## Agent generation and repair

Agents need bounded firing traces and independent rule coverage. A plausible rule set can omit cases or create feedback loops. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

CLIPS provides an embeddable engine. Its matching runtime and fact storage are part of the application footprint. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt optional rule engines with bounded execution. Defer implicit agenda execution from ordinary control flow. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-010, CON-033. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
