# 16. MATLAB

## Identity and evidence

MATLAB; mature proprietary numerical environment. Coverage number is the article's entry number, not a quality ranking. Consult [primary reference](https://www.mathworks.com/help/matlab/matlab_prog/vectorization.html); accessed 2026-10-24. Source identity, redirect, retrieval status and SHA-256 where available are in [the source ledger](../data/sources.json).

Evidence quality: **medium**. Qualitative mechanisms are supported by the linked primary reference; no comparative quantitative result is established. Direct retrieval was blocked or incomplete. Web evidence: Full vectorization page reviewed; matrix and array operations; R2026b.



## Advantage and enabling mechanism

[PRO-004](../MASTER_PROS.md#pro-004): Matrix and array primitives move numerical intent into optimized operations and reduce explicit index bookkeeping. Integrated visualization supports short experiment-to-observation loops.

## Disadvantage and root cause

[CON-016](../MASTER_CONS.md#con-016): Toolboxes, licenses, runtime distribution, and supported code-generation subsets constrain portability. A vectorized expression can still allocate costly temporaries.


## Agent generation and repair

Agents must track array dimensions, indexing conventions, and available toolboxes. Compare exact numerical behavior and allocation, not expression length. These are workload-specific design inferences, not measured language-model results. Initial parse, type-check and independent test success must be recorded separately. Token, syntax-error and repair-rate comparisons remain unrun for this entry.

## Types, resources, execution and deployment

MATLAB execution, MATLAB Runtime deployment, and generated C are separate products and capability sets. The mechanisms above identify relevant type, resource, concurrency or compilation lessons; they do not imply that this entry supplies all of them. Memory safety, external resource completion, data-race freedom, deadlock freedom and platform capability are separate properties. Any dimension not substantiated here is **unknown**, rather than assumed absent. Native and Wasm binary size, startup, memory and cross-compilation behavior are **unmeasured** for this entry. Hardware/host-bound languages require their own appropriate metrics.

## Initial disposition

Adapt shaped array interfaces and numerical experiment tooling. Defer a proprietary host dependency. This is a recommendation for Vive, not an agreed requirement or an implemented guarantee. Related costs and conflicts appear in the design coverage matrix.

## Finding trace and remaining work

The 2 extracted mechanism records map to PRO-004, CON-016. Evidence limits above apply to every record. Agent guidance, deployment cautions and the initial disposition are explicitly excluded from the factual finding count as design hypotheses or measurement protocols. Unknowns above are not counted as disadvantages. Follow-up: run the entry-relevant task or target protocol before making any comparative claim; obtain deeper normative evidence wherever the confidence label is limited.
