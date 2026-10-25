# 22. Scratch

## Identity and evidence

Scratch 3; visual educational blocks and VM. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://github.com/scratchfoundation/scratch-vm); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-043](../MASTER_PROS.md#pro-043): Blocks make many invalid syntax combinations unrepresentable and connect editing directly to execution. The transferable mechanism is constrained structural editing rather than a particular visual appearance.

## Disadvantage and root cause

[CON-044](../MASTER_CONS.md#con-044): Large block graphs can become cumbersome to diff, merge, and describe in text. A visual representation does not eliminate event ordering or shared-state mistakes.


## Agent generation and repair

Typed AST edits may offer the same syntax protection with textual review. Measure edit payload and context cost rather than assuming blocks help language models. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Scratch projects rely on a VM and media host. That footprint should not be mistaken for only the serialized project size. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt validated structural edits and immediate feedback. Defer block UI as the primary source representation. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-043, CON-044. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
