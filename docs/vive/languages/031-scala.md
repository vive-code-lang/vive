# 31. Scala

## Identity and evidence

Scala 3; JVM/JS/native ecosystem, not Scala 2 syntax. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.scala-lang.org/scala3/reference/contextual/index.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-002](../MASTER_PROS.md#pro-002): Traits, algebraic data modeling, and contextual parameters support reusable typed libraries. Explicitly resolved evidence can avoid repetitive dependency passing in complex applications.

## Disadvantage and root cause

[CON-007](../MASTER_CONS.md#con-007): Implicit/contextual search and powerful type-level features increase the amount of nonlocal information needed to explain an expression. Dense abstractions can move complexity into compiler search and diagnostics.


## Agent generation and repair

Agents should retrieve resolved contextual arguments and concrete inferred types. Compare explicit and implicit APIs on repair cost. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

JVM, Scala.js, and Scala Native provide distinct deployment routes with differing libraries and runtimes. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt algebraic modeling and explicit dictionaries. Defer open-ended implicit search in the first checker. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-002, CON-007. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
