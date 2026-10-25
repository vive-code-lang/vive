# 54. Bash

## Identity and evidence

GNU Bash; shell language, not a general-purpose native ABI. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.gnu.org/software/bash/manual/html_node/Shell-Expansions.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **medium**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established. Direct retrieval was blocked or incomplete. Web evidence: GNU manual expansion order and unquoted word splitting reviewed through web extracts.



## Advantage and enabling mechanism

[PRO-047](../MASTER_PROS.md#pro-047): Process composition and redirection reuse operating-system tools with little application scaffolding. Streaming byte interfaces make many operational tasks easy to prototype.

## Disadvantage and root cause

[CON-028](../MASTER_CONS.md#con-028): Word splitting, expansion, quoting, and pipeline status rules can silently alter arguments and failure behavior. Ambient environment and filesystem state complicate reproducibility.


## Agent generation and repair

Agents should pass argument arrays, quote values, and test spaces, empty strings, and failing pipeline stages. Count shell integration mistakes separately. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

Requires a shell plus external tools and OS facilities. A tiny script can have a large dependency footprint. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt typed process APIs and explicit exit statuses. Reject implicit splitting or string-to-command evaluation. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-047, CON-028. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
