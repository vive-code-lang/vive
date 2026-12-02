# Vive research

Research that spans the language, compiler, runtime and agent workflow belongs
here. Each study distinguishes inspected source, tested behavior, modeled
guarantees and proposed work. The implementation plans remain with their layers. Use the scope and state column to distinguish completed measurements, bounded qualifications and unresolved proposals. A study can retain a finished experiment while its proposed design remains open; follow the linked module guide for current behavior.

## Compiler, optimizer and native code

| Study | Scope and state |
| --- | --- |
| [Type system RFCs](type-system-rfcs.md) | Short proposals for safer APIs, independent package checking and formal guarantees. Open for discussion. |
| [AI-assisted proof and compiler research](ai-assisted-verification.md) | Three Astra reviews, primary-source scope and a staged Surface/Core plan for fixed proof obligations, refusal-preserving optimization and repair-first syntax; no implementation or benchmark claim |
| [Math corpus coverage and Vive design experiments](math-corpus-coverage/README.md) | Source ledger for the pinned OpenAI and Google releases, correction and proof-scope notes, and proposed Surface/Core experiments with independent controls |
| [Second Fable direction review](fable-second-review.md) | Resumed Fable 5.2 max consultation completed; corrected module/native recommendations preserve unread-source and estimated-claim limits |
| [Lean binding derivation](lean-surface-contract-derivation.md) | Current-source follow-up: derive mechanical declarations while preserving explicit refinements and policy; second Fable run exhausted quota without a report |
| [Mixing Surface and Core in one package](surface-core-interop.md) | Implemented bidirectional calls, stable declarations and separate compilation. The original UTF-8 code generation control and linked package tests distinguish proposal from qualification. |
| [Native library layout](native-library-layout.md) | Same-object linker size controls: 14,736 to 5,832 bytes in one word worker; mapping policy differs, no default/performance/deployment claim |
| [Independent Fable direction review](fable-direction-review.md) | Verified Fable 5.2 source review with corrected dispositions: shared call plans first; cleanup, authoring, carrier and sharing experiments remain bounded candidates |
| [Core compiler design review](core-compiler-design-review.md) | Checked loop semantics, typed lowering plans, SSA fact ownership and the Core/LLVM boundary, informed by the measured byte-fold change. |
| [Linear-space compiler algorithms](compiler-scaling-design.md) | The [implementation and scaling measurements](../../benchmarks/results/2026-11-14-linear-compiler/README.md) cover type admission, SSA, bounds and package loading. The design records the outstanding whole-build memory bounds. |
| [Embedded build inputs](embedded-build-inputs/README.md) | Six isolated warm/cold/fix controls reproduce missing include invalidation; focused Core fix owned by Jeff, no existing-artifact staleness or speed claim |
| [Qualification dependencies](qualification-footprints.md) | Proposed command-specific installation/provider profiles and causal invalidation controls; existing exact-tree policy remains unchanged |
| [Generated control depth](generated-control-depth.md) | Retained rustc parser-stack failure on checked Surface/Core output; explicit tool-envelope replay and proposed renderer-depth controls, without performance or default-stack qualification |
| [Core optimization and standard-library representations](optimization-policy.md) | Proposed storage and value analyses, loop and scan abstractions, and target-aware decisions grounded in the 44-case native suite |
| [Trusted tool installations](trusted-tool-installations.md) | Relocatable producer/query selection; tool trust, provenance and fresh admission stay separate; proposed installation gates only |
| [Cross-root native sharing](cross-root-native-sharing.md) | Source review of separate root lowering and internal export-local wrappers; matched LTO and joint multi-root planning remain unselected experiments |
| [Native code ownership and runtime qualification](native-code-boundary.md) | Core, standard-library and application-port ownership and qualification boundaries. |

## Language values, storage and ownership

| Study | Scope and state |
| --- | --- |
| [Values, use contracts and call transport](value-use-and-call-transport.md) | Independent Astra/Opus review and resolved corrections; staged Core/Surface work with existing defaults preserved |
| [Read, identity and capture controls](read-contract-controls.md) | First bounded S1 comparison of explicit snapshot/place/stable-shallow policies; finite model only, no new language default |
| [Pinning, places and duties](pinning-and-duty-controls.md) | Explicit handle/place/loan and exact protocol-duty histories with separately frozen additions; prospective finite models, not compiler admission |
| [Object-model controls](object-model-controls.md) | Source, tool pins, failed predictions, fresh replay and finite actual-Core summary checks; no native theorem or performance claim |
| [Stored resource outcomes](stored-resource-outcomes.md) | Core library and separate inline research; custody, scope, refusal and fault gates before any Surface storage extension |
| [Read-only word-span entry](readonly-word-spans.md) | Qualified bounded Source/Core/Reference/native connector; raw carrier versus element-domain validity, scalar limits, host duties and retained independent evidence |
| [Checked projection catalogs](checked-projection-catalogs.md) | Bounded private groups are implemented and qualified; [complete accounting](../../surface/tests/projection-catalog/accounting/README.md) misses the minimum 2× gate, with broader catalogs still proposed |
| [Signed domain admission](signed-domain-admission.md) | Source-reviewed Core support and unresolved Surface semantic and transport work; no new signed default. |

## Operations, resources and host boundaries

| Study | Scope and state |
| --- | --- |
| [Checked async operation contracts](async-operation-contracts.md) | Nuclei source research and independent Opus 5.5 xhigh review; staged cancellation, completion and buffer-custody work; no async/runtime adoption |
| [Write progress and terminal custody](write-progress-and-terminal-custody.md) | Buffered-writer contract selection: zero-progress refusal, known prefixes, uncertainty and consumed terminal errors; eight-history profile qualified separately; broader progress remains open |
| [Consuming owners and multi-arm result bindings](owning-variant-call-inputs.md) | Concrete Source binder gap versus an authored Core factory workaround; prospective uncertainty cases, no admission or runtime result |
| [Query cancellation ownership](query-cancellation-ownership.md) | Parent-death, supervisor and cgroup alternatives; six proposed leaf controls; no changed runtime approval or cancellation execution |
| [Operation-contract corpus](operation-contracts.md) | Prospective S1 owned-read histories, intermediate access/custody observations and explicit unresolved shutdown; Surface/OS adapters pending |
| [Operation source boundary](operation-source-boundary.md) | Core-reviewed S5 boundary for exact views and split duties; private terminal and whole-operation forwarding subsets are implemented; branch plans have separate internal qualification, while owning Surface bodies and OS adapters remain pending |
| [Complete operation composition](operation-composition.md) | D60 qualifies one private lexical client with explicit incoming roles and static handlers; original unequal-frame forms still refuse; stored alternatives and physical I/O remain separate |
| [Borrowed bytes and library outcomes](borrowed-byte-calls.md) | Internal word/byte, mutation and host-publication evidence; 432 actual FFmpeg packet histories with 288 complete checked records matching stock; normal admission and matched cost gates remain pending |
| [Borrowed host contracts for ordering](host-ordering-contracts.md) | Separate S2/S5 host-schema, outcome, lifetime/stability and original-object connector plan; metadata completeness does not admit host objects into Source |

## Source studies and agent workflows

| Study | Scope and state |
| --- | --- |
| [Bend 2 source study](bend-2-source-study.md) | Pinned checker/kernel/codegen/runtime/history review, eight local probes and bounded cross-layer experiments; no Bend backend or runtime adoption |
| [Authored origins through elaboration](authored-origin-correspondence.md) | Pinned Rust MIR, MLIR and Clang source review; explicit source/lookup/lineage/final-Binding distinctions for a default-off internal Surface experiment, with no public authority or native proof |
| [Agent authoring and deployment](agent-authoring-and-deployment.md) | Prior art and experiments connecting compact agent decisions, checked editing and code sharing; candidates and measured subsets stay distinct |
| [Staged schema maintenance](staged-schema-maintenance.md) | Source-only Surface/Core task candidate separating count, flush/sync order, consuming close and publication; no registered study or runtime result |
| [Future leads](future.md) | Deferred work, including ra-jit-style incremental compilation after feature/performance gates |

## Retained research and evidence

The earlier research series and experiment bundles keep their recorded locations
so source pins, reproduction scripts and historical result paths stay together.
Use this index to find the cross-layer material without duplicating it.

| Collection | Read first |
| --- | --- |
| Language design and prior art | [100-language audit](../vive/02-language-audit.md), [first principles](../vive/17-first-principles.md), [architecture](../vive/04-architecture.md) |
| Resource and concurrency guarantees | [Recovered Surface/Core design](../vive/20-vive-2-design.md), [resources and SSH](../vive/07-resources-and-ssh.md), [parallelism](../vive/08-parallelism.md) |
| Binary size and deployment | [Size studies](../vive/14-size-optimization.md), [deployment](../vive/09-deployment-and-size.md), [evaluation](../vive/11-evaluation.md) |
| Application research | [DefraDB source investigation](../vive/research/defradb-2026-10-25/README.md), [substitution study](../vive/research/defradb-substitution.md) |
| Formal evidence | [Independent Lean model](../vive/19-lean-core.md), [Core guarantee boundaries](../../core/DESIGN.md) |

Layer-specific syntax, decisions and active progress belong in
[`surface/`](../../surface/README.md) and [`core/`](../../core/README.md).
Tests and raw measurements stay beside the code or in their established result
bundles. Broad new research goes here and links to the relevant development phase.
