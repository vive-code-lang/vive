# Surface research and evidence map

The research remains at its original paths. Surface owns this consolidation and the active [plan](PLAN.md), not a replacement set of research catalogues. The current decision status is in [DECISIONS.md](DECISIONS.md).

## Source hierarchy

Later explicit owner decisions take precedence over contrary assumptions in the original brief or older proposals. The [original brief](../docs/project-brief.txt) defines the research ambition and required studies. The first-principles review reopens production design choices; executable prototypes establish only their documented subsets. Core source and pinned experiments establish their own current boundaries.

| Source | What to carry into Surface | Remaining limit |
| --- | --- | --- |
| [100-language audit](../docs/vive/02-language-audit.md), [coverage ledger](../docs/vive/data/coverage.json) | Mechanisms and workload conditions across all 100 entries | Historical/source gaps remain recorded; inventory coverage is not universal performance evidence |
| [MASTER_PROS](../docs/vive/MASTER_PROS.md), [MASTER_CONS](../docs/vive/MASTER_CONS.md) | The two canonical catalogues: 47 advantages and 44 limitations | Do not create additional master lists or promise every conflicting advantage simultaneously |
| [Design dispositions](../docs/vive/design-coverage.md), [machine ledger](../docs/vive/data/design-coverage.json) | All 91 finding dispositions, tradeoffs, costs and validation obligations | Proposed mechanisms are not achieved capabilities |
| [Requirements](../docs/vive/05-requirements.md), [machine requirements](../docs/vive/data/requirements.json) | REQ-001 through REQ-024 and their acceptance conditions | Quantitative hurdles remain provisional; full acceptance is unrun |
| [Architecture alternatives](../docs/vive/04-architecture.md) | Composable mechanisms, optional runtime, closed interfaces and competing architectures | Older familiar-source/Rust-backend recommendations are not final Surface choices |
| [First-principles review](../docs/vive/17-first-principles.md), [gate ledger](../docs/vive/data/first-principles-gates.json) | Agent task cost; meaning/contract/representation split; G0-G6 | Production syntax, numeric fallback, memory and backend choices require evidence |
| [Numeric frontend](../docs/vive/18-domain-frontend.md), [raw results](../docs/vive/results/domain-frontend.json) | Declared domains, monomorphic inference, guards and API fingerprints as executable controls | Signed 64-bit transport; no automatic narrow storage, broad effects or integrated Surface/Core compiler |
| [Resource/SSH study](../docs/vive/07-resources-and-ssh.md), [parallelism study](../docs/vive/08-parallelism.md) | Lifecycle, cancellation and concurrent-checking requirements | Controlled fixtures and models do not establish remote completion or every platform capability |
| [Size experiments](../docs/vive/14-size-optimization.md), [Defra baselines](../docs/vive/15-defra-baselines.md) | Share retained bodies, inspect feature roots, compare equivalent complete deployments | Small kernels and default Go/Rust binaries with different features are not a parity win |
| [DefraDB design study](../docs/vive/19-defradb-language-design.md), [substitution plan](../docs/vive/research/defradb-substitution.md) | Typed views, lawful planner rewrites, explicit errors, host ownership and staged migration | Database semantics, current helper results and full product parity are distinct |
| [Recovered Surface/Core design](../docs/vive/20-vive-2-design.md), [preservation ledger](FEATURES.md) | Six independent value facts, scope/observation distinction, recovery, progress, traversal, proof-aware lowering and concrete joint handoffs | Earlier compiler ancestry, current Core models, native experiments and proposed Surface notation are not interchangeable evidence |
| [Core design](../core/DESIGN.md), [Core source guide](../core/examples/README.md), [pilot](../core/bench/defradb-ordering/README.md) | Existing checked target and independent execution/integration evidence | Surface translation and future host-view/borrowed interfaces need separate validation |
| [Compiler scaling design](../docs/research/compiler-scaling-design.md) and [implementation study](../benchmarks/results/2026-11-14-linear-compiler/README.md) | Dependency-driven inference and streamed exports have landed. The [Surface plan](PLAN.md#compiler-scaling-follow-ups) names the remaining work. | M5 compilation, rebuild and native measurements cover the published workloads. Dense state and expanded specializations still limit the whole-build memory bound. |
| [Independent Lean checkpoint](../docs/vive/19-lean-core.md) | Scope-aware formal evidence and reproducible axiom audit | Separate proof project; not an end-to-end production compiler theorem |
| [Evaluation](../docs/vive/11-evaluation.md), [original roadmap](../docs/vive/13-roadmap.md) | Independent oracles, held-out agent tasks, full accounting and B001-B017 | Historical estimates are not a new implementation schedule |

The [independent Fable 5.2 direction review](../docs/research/fable-direction-review.md)
selects shared call planning as the next bounded experiment. Its corrected
dispositions keep cleanup, syntax, sharing and physical carriers as candidates,
not measured wins or adopted defaults.

## Evidence that must not be overstated

- The numeric-domain report records 3,774 valid native checks, 48 sampled native traps and 4,647 Wasm cases. These validate the numeric prototype, not Surface.
- The older 1,848-byte native / 243-byte Wasm kernel and the bounded-domain 1,792-byte / 210-byte artifacts have different contracts/export sets. They are separate experiments, not a direct reduction claim.
- The 64-layout body-sharing experiment motivates sharing and selective specialization. Dictionary, metadata, application behavior and total deployment costs remain part of acceptance.
- Retained Defra generic families total roughly 10.3 MB of executable code; that is attribution, not a removable-byte forecast. Conservative safe linker folding saved zero bytes in that control.
- Recorded ordering-pilot work passes a 251,199-case differential corpus and retains real query-crate test evidence. Initial copy/packing-inclusive native calls are slower than direct Rust. Later controls and renderer probes have their own revisions; neither a prepared-input timing nor a successful model proof establishes the final host-data interop target.
- The newer [direct-host integration](../core/bench/defradb-ordering/integration/direct/README.md) retains results for 251,199 original-name cases, 18 string edge cases and 652 query tests, with zero Rust allocator attempts in its sampled helper calls. Its host compiler and review boundary are separate from the ordinary owned-buffer proof; final pinned performance and full-database claims remain open.
- The complete Defra feature-parity, deployment-size and throughput gate is still open. Historical headline Go/Rust CLI sizes use different capability bundles.

These are retained results, not new runs performed by this documentation consolidation. Consult raw reports for source/toolchain pins and limitations before using numbers.

## How to resume

The [structured-latch review](tests/count-iteration/latch/RESEARCH.md) identifies
one local construction fact before considering a general range engine. Two
Lean 4.19/Init arithmetic lemmas check with empty axiom footprints; the frontend
premises and native correspondence remain trusted/unproved. Independent scalar,
real Core writeback and refusal fixtures are frozen before guard changes.
That study preceded the [qualified unit-latch implementation](../docs/research/results/surface-for-latch/summary.json),
which removes only 35 guards across 32 products under its separate premises.
Recurrence elimination, wider domains,
performance and whole-agent acceptance are separate work.

Read `PROGRESS.json`, choose the next bounded milestone from `PLAN.md`, consult the relevant decision IDs and retrieve only the source sections needed. Keep the original requirement/finding IDs in tests, design changes and measurement reports. Update implementation and evidence status independently; document unrun or unsupported behavior explicitly.

Jeff's recovered design synthesis at [20-vive-2-design.md](../docs/vive/20-vive-2-design.md) is published and reviewed. [FEATURES.md](FEATURES.md) tracks 38 extracted entries from its seven substantive sections, plus four current/retained owner directions. [SYNTAX.md](SYNTAX.md) records how its interface and compositional-value ideas inform the next candidate. This does not silently freeze its sketches as production grammar or import the earlier Rust/LLVM compiler.

## Bend 2: intent, evidence and erased execution

The owner-requested [cross-layer source study](../docs/research/bend-2-source-study.md)
pins Bend 2 at `9d514f3b`, not Bend 1/HVM. It inspects its affine dependent
checker, separate Lean kernel, unproved elaboration, codegen/reachability,
CPU/GPU runtime, effects, gates, benchmarks and recent regression history.
Eight independently authored probes yield three checker refusals, ten native
and five JS observations; the official Bun proof gate and Lean kernel were not
run. Proof-only cases emit identical C, while an accepted unbalanced Array
demonstrates the documented mathematical/native representation gap.

The useful follow-ups are obligation/specification-dependency coverage, bounded
checking, proof erasure/translation validation, retained-root explanations,
contract-preserving layout/reuse and transactional evidence caches. Optional pure
fork/join work stays behind S5/S6 contracts and complete cost gates. Affine use
does not replace linear resource or ordered channel-protocol obligations.
The study extends existing S1/S4/S5/S6 work without a new feature catalogue,
proof backend, tagged-word ABI or mandatory runtime. Core owns any Core changes;
the later bounded Surface failure-scope gate has its
[separate completed qualification](../docs/research/results/surface-count-scopes/runtime-summary.json).

## Borrowed bytes and library outcomes

The [borrowed-byte/library boundary study](../docs/research/borrowed-byte-calls.md)
uses the real AV1 packet caller as a bounded S2 connector. Its internal structured
word slice passes 160 Reference/480 native observations and detects four admitted
mutations in 24/72 more. Internal byte execution passes 26,934/81,018, including
432 guarded-window calls; host publication adds 126 native controls. Six byte
mutations are detected in 72 Reference/432 native observations. The actual
FFmpeg packet receiver passes 432 histories; all 288 checked records match stock
byte for byte, and 7,600 Source header calls execute without traps/publication
violations. Normal byte admission and matched uninstrumented cost gates remain
pending. This does
not change normal named-outcome prototypes, grant foreign execution, or establish
whole-agent savings.

The later [equal-contract header costs](tests/libraries/borrowed-bytes/av1/costs/README.md)
retain O2 size equality and compile/setup losses. The
[bounded export-group study](tests/libraries/borrowed-bytes/av1/batch/README.md)
preserves all 30 original clients and lowers summed five-export command time
24.6–28.1% in the internal experiment. The independent
[public-tool corpus](tests/export-groups/PLAN.md) now precedes a pure scalar/module
proposal; provider snapshots and normal byte admission stay separate gates.

## Value use and call transport

The [joint study](../docs/research/value-use-and-call-transport.md) and its
[retained controls](../docs/research/object-model-controls.md) resolve the
owner/Jeff brainstorm through independent Astra/Opus research and adversarial
reviews. The [review record](../docs/research/results/object-model/review.json)
preserves the agreed corrections and open choices. Surface's [phase additions](PLAN.md#value-use-contracts-and-call-transport)
reuse Core's semantic/native machinery, preserve current snapshots and ordinary
formal contracts, and require independent policy/behavior/cost evidence before
new defaults. No inferred register/memory class, production grammar, native
theorem or whole-agent gain is adopted by this research.

## Nuclei: operation contracts and optional execution

The owner-requested [source study](../docs/research/async-operation-contracts.md) inspects Nuclei's unreleased
0.5 source at `690c9376`, not the older 0.4 documentation. It traces submission,
abandoned reads/writes, task cancellation, shutdown and generation reuse.
The useful extension is reusable checked operation obligations: cancellation,
task termination, device quiescence and external effects remain separate.
Its findings enter S1 contract tests, S5's first bounded async path and S6's
optional runtime/size comparisons. Current S2 collection work proceeds first.
The study records source citations, limited standalone tests and explicit unrun
runtime/proof/performance gates; it does not establish a Vive efficiency win.

## Agent generation and optimization follow-up

The owner's minimum 2x efficiency clarification motivates the execution priorities in [PLAN.md](PLAN.md#realistic-path-from-the-master-findings). The following primary sources support mechanisms to investigate. Their results are not Vive measurements.

- [Type-Constrained Code Generation with Language Models, PLDI 2025](https://arxiv.org/abs/2504.09246): develops a formal typed generation method and a TypeScript implementation, with fewer compilation errors and improved functional correctness on its synthesis/translation/repair evaluations. This motivates typed holes and compiler-guided edits; it supplies no general guarantee for Surface ownership, resource protocols or user intent.
- [XGrammar, MLSys 2025](https://arxiv.org/abs/2411.15100): studies efficient context-free grammar constraints during model decoding. Syntax control is a possible agent integration, subject to provider support and end-to-end cost. It does not establish semantic correctness, fewer billed tokens or a Surface speedup.
- [Swift compiler architecture](https://www.swift.org/documentation/swift-compiler/): separates parsing, semantic analysis, mandatory correctness transformations and optional high-level optimizations including specialization and reference-counting optimization. This supports preserving clear compiler phases while evaluating bounded specialization; it is not evidence that an added Vive backend would be cheap or smaller.

These reinforce existing PRO-017/018/024/033/039/040/043/047 and CON-007/015/018/023/026/027/031/037 obligations. The original findings, Core proof boundaries and unrun agent/deployment gates remain authoritative for their recorded scope.

The [2026-10-26 authoring and deployment review](../docs/research/agent-authoring-and-deployment.md) adds primary precedents from Hazel, MPS's agent toolkit, Unison, Synquid, Granule and LLVM. It proposes three bounded authoring experiments and contract-aware sharing, with explicit negative-result criteria. It does not establish unprecedented syntax or a new performance result. Its binary arithmetic reuses the pinned historical evidence above and is labeled accordingly.

The [translation-validation follow-up](../docs/research/agent-authoring-and-deployment.md#follow-up-validate-the-translation-not-just-its-endpoints) adds Alive2 as scoped prior art for checking compiler transformations. Keep bounded LLVM validation separate from a Surface/Core translation proof. The first scalar path now has [independent semantic and native integration evidence](../docs/spec/results/surface-scalar.json); it remains finite testing, not translation validation or a compiler proof. The [plan's current checkpoint](PLAN.md#current-checkpoint-and-immediate-priority) orders further experiments by their actual prerequisites and makes explicit when an idea should be dropped.

## Host policy authoring: measure the boundary ceremony

The [Source-owned ordering client](tests/host-ordering/algorithm/source.vive)
at `871d511da` uses six transparent accessors from provider `c642f77a8`.
Its initial component counts, using tiktoken 0.12.0 on the complete UTF-8 files,
are:

| Authored component | cl100k_base | o200k_base |
| --- | ---: | ---: |
| Source client, including types and six prototypes | 529 | 538 |
| New Core accessor provider, including its import | 489 | 490 |

These static counts exclude the imported schema/control file, discovery,
contexts, generated artifacts and repairs. The subsequent first-36
[guarded/native qualification](tests/host-ordering/algorithm/CONTRACT.md#development-implementation)
preserves that finite input scope. There is no matched Core cost
control or whole-agent result for this client yet; do not convert this table
into an efficiency ratio.

The provider adds substantial cold authoring cost. Two follow-up hypotheses
deserve a bounded comparison after qualification: checked scalar projections
whose Core field/get plumbing is generated, and reusable typed handling of a
common ordinary-error policy. Preserve bounds, exact names, evaluation order,
selected-result guards and the distinction between ordinary error and trap.
Direct projections also need explicit nonescape and stable-backing rules.
Choose their concrete syntax through independent cases and complete costs;
these hypotheses authorize no new admission, shorthand or implicit conversion.

## Selected context and executable provenance

The [custody-site packet](tests/context/custody/README.md) freezes independent
identities/duties before internal collection. The
[qualification](../docs/research/results/surface-custody-context/summary.json)
retains the original false-empty stale-model counterexample, corrected guards
and exact producing pins. Source-only observations do not authenticate provider
behavior or client Core admission.

The [cross-layer provenance review](../docs/research/checked-context-provenance.md)
compares verified development sources with captured installed compiler/query
artifacts. It records why disk hashes alone do not identify loaded Python code,
why full interface freshness matters, and how a small explicit installation may
avoid rereading unrelated mutable checkout inputs. Loader/query seals, actual
edit behavior and complete costs remain unqualified; no public basis or new
compiler distribution default is selected.


### Authored origins through elaboration

[Source-location and identity review](../docs/research/authored-origin-correspondence.md)
compares pinned Rust MIR, MLIR and Clang mechanisms. It informs the independent
[scoped-origin controls](tests/context/scope-origins/PLAN.md), preserving authored
visibility, explicit transformation lineage and final Binding identity. The
internal experiment is default-off; public facts/edit authority, native mapping
and whole-agent savings remain separately unqualified.
