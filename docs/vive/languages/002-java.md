# 2. Java

## Identity and evidence

Java language/JVM; mature managed application platform. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://docs.oracle.com/javase/specs/jls/se24/html/index.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-032](../MASTER_PROS.md#pro-032): Class files and the JVM separate application code from machine code. Verified execution and managed references remove many manual memory obligations; deployed class libraries provide substantial application infrastructure.

## Disadvantage and root cause

[CON-031](../MASTER_CONS.md#con-031): A portable application still requires a compatible runtime and libraries. GC and initialization have memory and startup costs; native images alter reflection, loading, and packaging constraints rather than making those costs disappear.

## Further extracted mechanisms

- [PRO-002](../MASTER_PROS.md#pro-002): Declared classes and interfaces separate a nominal API from an implementing class, allowing clients to depend on a stable contract.


## Agent generation and repair

Explicit nominal APIs and stable package structure support local edits. Agent comparisons must include dependency loading, exceptions, and framework conventions. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

The JVM is the deployment contract. Native-image and browser Wasm routes are separate toolchains, not inherent Java language guarantees. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt verified intermediate forms and explicit interfaces. Defer a mandatory VM for native kernels. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 3 extracted mechanism records map to PRO-032, CON-031, PRO-002. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
