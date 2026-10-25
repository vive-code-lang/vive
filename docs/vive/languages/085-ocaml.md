# 85. OCaml

## Identity and evidence

OCaml 5 family; distinct ML dialect and runtime. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://ocaml.org/manual/5.3/parallelism.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-030](../MASTER_PROS.md#pro-030): Domains and explicit synchronization support shared-memory parallelism while retaining algebraic data and type inference. A mature native compiler offers a useful functional-systems baseline.

## Disadvantage and root cause

[CON-029](../MASTER_CONS.md#con-029): A memory-safe language with parallel primitives does not automatically prove race freedom or protocol correctness. Synchronization, GC, and effects require explicit reasoning.

## Further extracted mechanisms

- [PRO-017](../MASTER_PROS.md#pro-017): Local inferred types and explicit module interfaces remain useful in a parallel runtime, but do not themselves prove synchronization correctness.


## Agent generation and repair

Agents should distinguish memory safety from data-race and deadlock guarantees. Measure domain startup and small-work scheduling overhead. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Native and bytecode runtimes have different footprints; JavaScript and Wasm routes involve additional toolchains and compatibility constraints. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt local inference and explicit parallel boundaries. Require task-transfer rules beyond memory safety. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 3 extracted mechanism records map to PRO-030, CON-029, PRO-017. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
