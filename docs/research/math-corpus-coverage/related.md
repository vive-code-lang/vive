# Related AI, verification and compiler work

This bibliography follows the sources used in the [first review](../ai-assisted-verification.md#recent-lab-and-programming-language-work) and adds direct controls that could change an experiment. These 17 previously linked resources and two follow-ups are separate from the OpenAI and Google source-ledger counts. Reported results belong to their authors and conditions; this study did not rerun their proofs, training, measurements, compilers or deployments. The prose gives the inspected focus rather than implying full proof replay.

## Proof production, statement freeze and separate checking

| Source and inspected focus | Concrete lab finding or method | Vive use and limit |
| --- | --- | --- |
| [AlphaProof Code][alpha], Sections 4-6, process assumptions and preservation | Fixes an AArch64 ELF and an explicit process environment. A trusted event projection plus refinement relates binary traces to symbolic ones; the theorem explicitly handles explained prefixes and a separate cryptographic model. | Freeze the native observer and target flags before checking optimization. Add a negative that changes a visible prefix. No proof of arbitrary Signal deployments, C code or Vive host adapters. |
| [CompCert4Lean][compcert], Sections 3.2-3.3 and evaluation | Integrates parallel work only after checking ownership, declarations and build; separately audits computational definitions and theorem statements against Rocq before freezing the proof baseline. Authors report 4,908 reconstruction obligations. | Give workers small checked interfaces and an independently authored correspondence audit. A closed audit is not proof of complete coverage. Neither parsing nor OS behavior follows from the typed CompCert C-to-x86-64 proof. |
| [EasyProver and Aegis][easy], methodology and harder extracted-program cohort | Maintains fixed proof/refutation targets. The reported harder cohort proves 1,054 of 2,000 sampled statements inside its per-statement budget. The separate extraction comparison is empirical. | In a frozen Vive cohort preserve unknown/refuted/unsupported results and denominators. Inferred intent, extraction correspondence and theorem replay are separate evidence. |
| [Anthropic Fermat initial run][fermat], setup and proof workflow | Decomposed the target into a statement DAG, with reviewers and proof attempts in separate roles. | Freeze definitions and lemmas by an owner before independent tactics or agent workers run. Supplying a mathematical milestone is different from discovering it. |
| [Anthropic Fermat November rerun][rerun], prompting and grader | Presupplied 60 statements including a final theorem; 1,000 isolated agents coordinated using Git and a task database. Final scoring used separately supplied checks. | Treat that as proof construction with provided obligations, not unguided discovery. Charge prerequisites at any equivalent Vive budget. Prefer a one-to-three-obligation test. |
| [Anthropic VP/VNP][vp], `Statement.lean`, README and proof correspondence | Author reports separate challenge, Comparator and `nanoda` checks for an arithmetic separation; the paper discusses where numbered theorems and Lean statements differ. No mathematician independently checked this artifact according to its README. | Freeze both the intended prose claim and interpreted target before any translation. No conclusion about Boolean P vs NP, the separate OpenAI proof, or useful compiler cost. |
| [Lean 4.35.0][lean], validation and trust policy | `lake check` replays a project's export and reports nonstandard axioms; `lake comparator` compares selected declarations with separately prepared challenges, then checks allowed axioms and proof validity. Linux sandbox and bundled independent kernels are available under stated modes. | Candidate offline exporter/sidecar for one frozen rule only; no silent Core toolchain bump, no new imports or widened `propext`-only policy for the independent model. A matched Lean statement can still express the wrong intended contract. |

## Compiler and implementation correspondence

| Source and inspected focus | Concrete lab finding or method | Vive use and limit |
| --- | --- | --- |
| [R2C2][r2c2], approach, representation bridge and results | Relates C- and Rust-derived LLVM programs through a common abstraction and library models. Of 519 cases, authors report 486 refinements and three counterexamples. | Reuse a small representation/observation bridge per admitted profile; preserve the remaining 30 as not established by those outcomes. LLVM refinement in that model does not verify native ABI or host behavior. |
| [Axon][axon], introduction and checked pipeline | An untrusted optimizer generates evidence consumed by a verified checker; proof, translation validation and test coverage have separate scope. | Emit optional proposal evidence for one Core rewrite while the ordinary checked pass stays authoritative. Keep explicit source- and target-rendering obligations. |
| [Claude's C compiler][claude-c], verifier and Linux debugging | An independently selected GCC oracle isolated failures in a monolithic kernel build. Fast narrow checks and compact diagnostics sustained work. | Maintain one independent conservative Core/native comparator per semantic boundary. A reportedly successful Linux build is not conformance; cost and session count don't establish productivity. |
| [Anthropic Messages API migration][migration], tests, shadowing and checkpoints | Authors report about 98% test success but only about a quarter of compared inputs initially matching; over 100 ported assertions were weakened. They replayed one nondeterministic model output rather than repeating the actual effect. | Test source handling, checked graphs, Core observations and native publication separately with a stable input trace. Do not duplicate nonrepeatable effects to measure equivalence. Production shadowing still does not imply a theorem. |
| [FlashProve][flash], online/offline protocol and verifier separation | An exact committed inference statement and a Lean verifier are distinguished from the independently implemented fast C++ verifier. The reported evaluation checks individual tokens for a named quantized model/window. | An optional proof for a reference checker must not be attributed to a separately implemented fast consumer. No inference-proof or cryptographic runtime dependency for Vive. |
| [Alive2][alive], bounded validation and undefined behavior | Checks LLVM transformations under an explicit model; loop unrolling makes coverage bounded. | Good counterexample baseline for selected fixed-width or memory rules. Preserve separate Vive lifetime/refusal/mutation semantics, and say `unsupported` outside the checked envelope. |
| [Aeneas][aeneas], borrow-centric functional translation | For the supported Rust subset, models borrow-ending updates and translates to a functional proof representation. | A useful comparison for exact borrowers and returned owners. It is not a proof of Vive source custody, fail variants, native ABI or external effects. |

## Authoring, retrieval and search cost

| Source and inspected focus | Concrete lab finding or method | Vive use and limit |
| --- | --- | --- |
| [LeanDojo][dojo], premise extraction and split design | Selects from accessible declarations with hard negatives and a split whose proofs need previously unused premises. | Hold out provider and obligation families, not random near-duplicates. Compare scoped retrieval and full context with equal tools, setup and budget. |
| [Type-constrained code generation][typegen], formal fragment and TypeScript evaluation | Computes restrictions from types during decoding; evaluates its formal/type-system analogues and implementation independently from unrestricted generation. | Compare identical context with grammar, type and checked custody feedback separately. A syntactically/type-correct generation can still use the wrong resource, skip an effect or hallucinate intent. |
| [Leanstral 1.5][leanstral], training environments and evaluation | Alternates proof/refutation and repository-level feedback, with a report on large per-attempt budgets and model-specific guidance. | Give an offline prover a paid budget and explicit unknown state. Report tested vs correct vs truly new observations separately. Do not compare lab pass rates across unmatched problem sets and budgets. |
| [DeepSeek-Prover-V2][deepseek], abstract and subgoal decomposition procedure | Uses solved Lean subgoals to build training signals for recursive proof decomposition. | Test small interface-based decomposition against plain replay. This paper describes a different model from DeepSeek V4.1 Flash, which helped with the scanned corpus. Neither routes proofs into ordinary builds. |
| [AlphaEvolve][evolve], white paper and published evaluator examples | Retains and evolves candidates against cheap executable objective functions; reported wins are specific to chosen schedulers, kernels, arithmetic and evaluators. | A guarded offline optimizer study can allow proposal diversity while keeping equivalence and cost acceptance gates independent. Candidate search does not become a trusted compiler pass or a CPU speed guarantee. |

For practical adoption, use the [independent grading and metering protocol][meter], preserve current [Surface editing and freshness][edit] and [Core optimizer replay][opt], and apply the [six experiments](proposals.md) before considering any new public syntax or proof requirement.

## Useful methods that do not justify a feature

These are ledger IDs from the [indexed manuscripts](manuscripts.tsv). The
question is whether the useful method survives the change of problem.

| Source | Transfer to test or reject |
| --- | --- |
| `O242`, three-machine unit-job scheduling | Separate two claims: the retained boundary description covers all feasible histories, and composing those descriptions stays bounded. Use that split for a Core frontier report. The scheduling algorithm itself assumes explicit precedence edges, unit-size jobs and exactly three identical machines; none holds for an arbitrary Vive workload or async contract. |
| `O247`, shortest common superstring | Only literal static string fragments match the approximation objective. Recovering contiguous spellings does not preserve diagnostic bindings, revision identity or allowed visibility. No benefit to complete paid-token cost follows. Don't add a packing dependency; measure data roots first if a real size problem appears. |
| `O207`, log-space derandomization | Reproducible output is important in Vive, but a whole compiler analysis keeping per-edge mutable tables is not a fixed deterministic log-space simulation of a bounded-error decision. The approximate acceptance-probability construction is distinct from language-class equality. Keep the existing deterministic path. |
| `O227`, exact uniform contingency tables | Direct use as a sampler would require a test generator whose intended domain really is all nonnegative tables with fixed margins, with uniform law over tables and no forbidden cells. No such requirement was found in the selected controls. Borrow the route separation, not the sampler. |

The focused DeepSeek critique also suggested a separate optimizer benefit
ratio and a precision-budgeted approximate library result. Neither is selected:
static work estimates are not semantic admission, and the review identified no
consumer that needs a new approximate arithmetic contract. Keep measured
cost separate from proof validity. The Astra critiques tightened the selected
pilots: returned Surface constructors are not ordinary Core refusal exits,
and a bounded sampler is not evidence for inexpensive or exact numeric kernels.

[alpha]: https://google-deepmind.github.io/code-verification/
[compcert]: https://arxiv.org/html/2611.21084v1
[easy]: https://arxiv.org/html/2610.38174v1
[fermat]: https://www.anthropic.com/research/formalizing-fermats-last-theorem
[rerun]: https://claude.dev/blog/safely-scaling-multi-agent-teams-with-fable-5-2/
[vp]: https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp
[lean]: https://lean-lang.org/doc/reference/latest/releases/v4.35.0/
[r2c2]: https://arxiv.org/html/2611.18036v1
[axon]: https://arxiv.org/html/2605.01660v3
[claude-c]: https://www.anthropic.com/research/building-c-compiler
[migration]: https://www.anthropic.com/research/migrating-api-to-rust
[flash]: https://www.anthropic.com/research/provable-inference
[alive]: https://users.cs.utah.edu/~regehr/alive2-pldi21.pdf
[aeneas]: https://arxiv.org/abs/2206.07185
[dojo]: https://arxiv.org/abs/2306.15626
[typegen]: https://arxiv.org/abs/2504.09246
[leanstral]: https://mistral.ai/news/leanstral-1-5/
[deepseek]: https://arxiv.org/abs/2504.21801
[evolve]: https://deepmind.google/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/
[meter]: ../../../surface/authoring/acceptance/REGISTRATION.md
[edit]: ../../../surface/EDITING.md
[opt]: ../../../core/tools/optimizer.md
