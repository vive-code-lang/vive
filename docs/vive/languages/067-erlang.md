# 67. Erlang

## Identity and evidence

Erlang/OTP; mature concurrent service platform. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.erlang.org/doc/system/ref_man_processes.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-020](../MASTER_PROS.md#pro-020): Lightweight processes and message passing isolate ordinary mutable state. Monitoring and links make failures observable without sharing process-local memory directly.

## Disadvantage and root cause

[CON-022](../MASTER_CONS.md#con-022): Unbounded mailboxes, selective receive, and message accumulation can consume memory and delay progress. Process isolation does not provide automatic backpressure or application-level consistency.


## Agent generation and repair

Agents need queue bounds, protocol states, and failure ownership. Test stale replies, timeouts, and overload rather than only happy-path messages. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

BEAM is a required runtime for ordinary Erlang deployment. Distributed naming and networking are operational dependencies. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt isolated tasks and typed bounded channels. Defer transparent distributed actors from the initial core. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-020, CON-022. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
