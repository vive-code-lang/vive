# 18. Rust

## Identity and evidence

Rust reference; mature ownership-based native language. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://doc.rust-lang.org/reference/destructors.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.

Additional primary references: [Rust borrowing rules](https://doc.rust-lang.org/reference/expressions/operator-expr.html#borrow-operators), [Rust forget and destructor limits](https://doc.rust-lang.org/core/mem/fn.forget.html). Retrieval metadata is in [supporting-sources.json](../data/supporting-sources.json).

## Advantage and enabling mechanism

[PRO-029](../MASTER_PROS.md#pro-029): Moves, borrowing, and destruction support memory-safe value ownership without mandatory tracing GC. Trait-based sharing restrictions let libraries encode safe concurrent access.

## Disadvantage and root cause

[CON-005](../MASTER_CONS.md#con-005): Destructors can be skipped by leaks, forget, abort, or process termination. Drop is synchronous, so affine ownership is not a proof of an async or fallible close obligation.

## Further extracted mechanisms

- [PRO-006](../MASTER_PROS.md#pro-006): Drop scopes associate owned values with destructor execution on ordinary supported exits, with a specified reverse destruction order.
- [PRO-037](../MASTER_PROS.md#pro-037): Raw-pointer dereference and other unsafe operations create an explicit review boundary rather than acquiring safety from their surface types.
- [CON-004](../MASTER_CONS.md#con-004): Safe Rust wrappers can only uphold a foreign function contract if their unsafe implementation and declarations are correct.


## Agent generation and repair

Borrow diagnostics and unfamiliar lifetime relationships can increase repair cost. Test scoped APIs and API summaries against a new resource model before claiming improvement. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Rust already supports native and Wasm targets with substantial ecosystem reuse. Linking, generics, panic policy, and dependencies influence size. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt ownership and explicit unsafe boundaries. Explore stricter checked cleanup only where its obligation semantics improve real workloads. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 5 extracted mechanism records map to PRO-029, CON-005, PRO-006, PRO-037, CON-004. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
