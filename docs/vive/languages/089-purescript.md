# 89. PureScript

## Identity and evidence

PureScript; statically typed functional language compiling primarily to JavaScript. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://book.purescript.org/chapter8.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-012](../MASTER_PROS.md#pro-012): Explicit effectful computations and algebraic data make interaction boundaries visible in types. Pure values can be tested separately from host actions.

## Disadvantage and root cause

[CON-019](../MASTER_CONS.md#con-019): Foreign JavaScript code can violate declared assumptions; wrappers and runtime behavior remain outside the pure type model. Typeclass and effect abstractions introduce learning cost.


## Agent generation and repair

Agents need minimal concrete API examples and validated FFI wrappers. Count foreign glue and teaching context in token measurements. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

JavaScript host/runtime footprint belongs in deployment. Other backends require separate compatibility evidence. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit effects with compact diagnostics. Defer complex type-level encodings in ordinary user APIs. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-012, CON-019. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
