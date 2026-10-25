# 64. Eiffel

## Identity and evidence

Eiffel; ECMA standard and EiffelStudio ecosystem. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.eiffel.org/doc/eiffel/Design_by_Contract_and_Assertions); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-007](../MASTER_PROS.md#pro-007): Preconditions, postconditions, and invariants turn interface expectations into explicit executable contracts. They aid both callers and implementers in locating responsibility for a failure.

## Disadvantage and root cause

[CON-008](../MASTER_CONS.md#con-008): Runtime assertion success is not a proof of every execution. Assertion configuration, side effects, inheritance rules, and external resources limit what contracts establish.


## Agent generation and repair

Agents can use contracts as focused context and tests, but must not weaken assertions to make failing code pass. Include independent tests outside generated contracts. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Compiler/runtime and assertion settings affect footprint and behavior. A native target alone does not establish freestanding deployment. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt contracts and stable blame locations. Keep safety-critical checks consistent across development and release. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-007, CON-008. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
