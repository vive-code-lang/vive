# 78. Ladder Logic

## Identity and evidence

Ladder Logic family; IEC 61131-3 LD, CODESYS as accessible implementation. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://content.helpme-codesys.com/en/CODESYS%20LD%20FBD/_ldfbd_start_page.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **documented-qualitative**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established.



## Advantage and enabling mechanism

[PRO-041](../MASTER_PROS.md#pro-041): Contacts, coils, and scan-oriented control expose discrete industrial state transitions in a domain-recognizable form. Familiar circuit relationships help operators inspect behavior.

## Disadvantage and root cause

[CON-039](../MASTER_CONS.md#con-039): Scan order, device I/O, retained state, and vendor extensions influence results. Graphical similarity does not guarantee timing, safety certification, or physical system correctness.


## Agent generation and repair

Agents need scan-cycle and I/O semantics plus simulated plant tests. Verify fail-safe transitions, not only logical truth tables. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

PLC runtime and hardware are part of execution. Full normative IEC text was not acquired; vendor behavior is the reviewed evidence. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt explicit state-machine and timing contracts. Defer PLC certification and industrial runtime targets. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-041, CON-039. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
