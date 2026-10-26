# Surface development plan

This is the active Surface plan consolidated from the original brief, later owner decisions, the first-principles review, numeric experiments and the current Core handoff. It plans implementation; it does not claim a Surface compiler already exists. [Decision status](DECISIONS.md), [research provenance](RESEARCH.md) and [machine-readable checkpoint](PROGRESS.json) accompany it.

## Product objective

Make it cheaper and more reliable for an agent to produce, test, change and maintain correct software. Optimize the whole task: interface retrieval, generation, checking, diagnostics, repair, compilation, deployment and useful execution. Human source readability is secondary to measured agent success; documentation and inspection tools must remain readable. Intentional obfuscation is not a goal.

Measure these costs separately rather than hiding tradeoffs in one score:

- First-attempt parsing, semantic checking and independent-test success; eventual task success and repair rounds.
- Total model tokens, including teaching material, retrieved context, tool schemas, diagnostics and patches; observable reasoning usage where available.
- Cold and incremental check/compile/link latency, total CPU and peak memory.
- Complete installed and transferred deployment bytes, startup, peak memory, useful-work throughput and tail latency.

The long-term workload tracks include Rust-style systems/services, C++-style native/layout-sensitive work, Python-style scripting/data/library integration and Mojo-style CPU/GPU workloads. They require separate capability and accuracy comparisons. They are an ambition, not supported-platform or ecosystem-parity claims.

The ultimate application gate is feature-equivalent DefraDB with a smaller complete deployment and competitive performance. Preserve independent Go/Rust integration, FFI, migration, mixed-node and recovery tests. Partial ports are useful milestones but do not establish full parity.

## Roughly 2x token efficiency and bloat control

The owner requires Surface to target roughly twice the token efficiency of equivalent direct Core authoring: about **0.50 Surface/Core tokens** for matched source and for successful complete agent tasks. Measure both under the [token protocol](TOKENS.md), including teaching/API context, tool output and repair. This is a target, not a measured result or an automatic claim against other languages. Preserve the existing separate established-language comparisons.

Remove repeated labels, instruction temporaries, private slot partitions, routine state annotations, cleanup-edge boilerplate and capture plumbing through inference and elaboration. Retain explicit reusable contracts where they carry necessary meaning. Audit each feature's task benefit, canonical form, compiler/runtime cost and diagnostic/context burden. Do not trade away guarantees, omit independent tests, inflate the Core baseline or hide work in uncounted adapters to reach the target.

The [syntax lessons](SYNTAX.md) identify boundary access modes, direct outcome alternatives, scoped task observations and compositional values as leading mechanisms to test. The [feature ledger](FEATURES.md) prevents recovered guarantees from being lost during simplification.

## Architecture and responsibilities

```text
agent authoring tools
    -> Surface source / validated semantic edits
    -> parsing, names, closed interfaces, semantic checking and lowering
    -> Core source initially, or an agreed named-procedure interface later
    -> existing Core elaboration, checking and host admission
    -> reference execution or native lowering
```

Shahzad's team owns `surface/`: source forms, parsing, names, domain/type inference, diagnostics, interface summaries and lowering. Jeff's team owns `core/`: checked low-level semantics, runtime/native work, resource libraries and their interfaces. Coordinate any required Core extension before depending on it. The [Core interface guide](CORE_INTERFACE.md) records the reviewed boundary.

Higher-level means raising the abstraction available to agents, not requiring human-oriented syntax or a second execution runtime. Core supplies the fundamental checked operations and transitions. Surface conveniences should compose and erase into that foundation where possible; features with genuine runtime work must expose and justify their dependencies and costs. Do not add a Core primitive merely because Surface adds a spelling or convenience.

Reuse the root numeric prototype as a control and a source of tests. Do not copy it into Surface and label it integrated. The Core checker remains the checked lowering target; Surface still needs to establish the meaning and validity of its own source and the correctness of its translation.

The Surface implementation language is open. The earlier Rust frontend recommendation is a candidate, not an owner-imposed requirement. Use one existing Core execution path for bring-up before paying for another backend. The C bridge, structured Rust renderer probes and other backend experiments have different evidence and trust boundaries.

Use the minimum existing admission/rendering paths needed by the selected fixtures. The recovered joint handoff distinguishes ordinary System procedures, the public `nativeRust export` read-only host entry and the scoped-traversal Plan. Do not assume one entry already accepts every value/library family, or duplicate an execution semantics just to avoid agreeing a connector.

## Semantic contracts before notation

Separate a value's meaning, legal-value contract and physical representation. The leading experiment is domain-directed inference: state reusable contracts at API/schema boundaries, infer routine locals and private signatures, and keep exported interfaces closed and inspectable. A shorter spelling for a machine integer is not the design experiment.

Specify checked bounded arithmetic, explicit modular behavior, exact integers and approximate floating families independently. Keep semantic bounds separate from optimizer range facts. Preserve intermediate failures, evaluation order, narrowing checks and failure observability across development, size and speed profiles. Do not introduce a hidden multiprecision allocator merely because a value lacks an annotation. Underconstrained defaults, exact-integer fallback and precision policies remain experiments.

Wire formats, foreign calls, packed storage, tensors and hardware still need explicit layout/precision contracts. Inferred compact storage may change representation only while preserving the declared value semantics. Current Core word operations cannot silently stand in for every signed, exact or floating Surface operation.

Build a canonical contract corpus covering negative values, zero, boundaries, division/remainder signs, intermediate overflow, narrowing, wrapping, shifts, NaNs, signed zero and serialization. Start implementation with a declared subset and reject unsupported behavior explicitly.

## Safety and feature placement

Preserve Core ownership and resource transitions through every success, failure, branch, call and task boundary. Memory reclamation and remote protocol completion are different obligations. Test partial initialization, early returns, cancellation and fallible cleanup. The [general resource model](RESOURCES.md) defines reusable protocol admission across 24 profiles: files, sockets, SSH/TLS, HTTP bodies, database leases/transactions/cursors, guards/permits, tasks/channels/processes, callbacks, devices, arenas, foreign handles and more. SSH remains a required intact worked example, not the scope limit.

Infer routine moves, borrows and effects only when unambiguous. Public ownership, escape, capability, error and layout contracts must remain auditable. Scoped exclusive lending and library-specific cleanup-error policies are research directions that require agreement with Core, not completed Surface features. Database epsilon predicates must not silently become language or key equality.

Carry the recovered independent ownership, dependency/access, validity, representation, mobility and outcome/effect facts through products, selected sum arms and generic wrappers. Separate scope-owned jobs from result observations. A dropped observation must not lose an unobserved linear result; cancellation must not return memory before the relevant completion/quiescence evidence. Retain existing model guarantees and staged implementation limits from [FEATURES.md](FEATURES.md).

Typed concurrent-program admission, parallel compiler checking and runtime scheduling are three separate requirements. Preserve Core's bounded channel/session progress results as well as prefix safety. The ambition of stronger static concurrency checking than Erlang must be evaluated on explicit protocol/custody/borrow/progress cases with a pinned baseline, not reported as general language superiority or arbitrary deadlock freedom.

Place capabilities deliberately:

| Responsibility | Placement and cost control |
| --- | --- |
| Source syntax, names, inference, diagnostics | Surface; small deterministic rules and bounded checking |
| Checked resource/control-flow semantics and host admission | Core; preserve its guarantees and coordinate extensions |
| Ordinary containers and protocol abstractions | Libraries where possible; use current checked collections rather than reimplementing them |
| Networking, crypto, database engines, Python bridges, tensor/GPU support | Optional packages/adapters with explicit dependencies and target tests |
| Grammar masks, semantic edits, API retrieval, formatting | Agent/compiler tools; include schema and tool costs in evaluation |
| Debug metadata, traces, heavy optimization | Explicit build/tool options with deployment and latency accounting |

Pure kernels must not acquire mandatory schedulers, collectors, reflection tables, network stacks or language VMs. Shared representation-compatible bodies and descriptor-based drop/comparison code are size experiments. Specialization earns a bounded budget through measured useful-work improvement, including dictionary, metadata and compile costs.

## Agent reliability and compiler budgets

Compare familiar text, compact canonical text and revision-checked structured edits over the same semantics. Freeze no production syntax before the held-out authoring gate. Prefer a small unambiguous grammar and canonical operation spellings; measure tokenizer tokens rather than character count. Grammar-constrained generation can help parsing where supported, but it does not prove types, ownership or behavior. Do not silently repair ambiguous source.

Provide bounded diagnostics with stable codes, spans, symbols, expected/actual contracts and relevant dependencies. Expose compact API summaries. Revision-checked edits must reject stale inputs and recheck the affected dependency slice. A universal one-shot correctness guarantee is not attainable from syntax alone.

Bound inference, generic expansion, compile-time evaluation, diagnostics and optional optimization. Preserve checks when optimization evidence is missing or times out. Required safety evidence must be established or compilation must fail.

Use closed interfaces and dependency-tracked queries for incremental checking. Public range, effect, layout or ownership changes invalidate callers. Compare worker counts and cache modes for identical diagnostics and checked results. Give small projects a sequential path when parallel scheduling costs more than it saves. Runtime parallelism is a separate requirement from parallel compiler checking.

## Milestones and gates

These are deliverable gates, not calendar promises. Preserve the existing G0-G6 and B001-B017 identifiers in the research roadmap.

| Surface milestone | Deliverable | Exit evidence | Existing gate/backlog |
| --- | --- | --- | --- |
| S0 — consolidated context | This plan, decision ledger, Core boundary, evidence map and checkpoint | Source links and status claims checked; no implementation implied | Research/context checkpoint |
| S1 — semantic baseline | Versioned value/resource/concurrency contract corpus and declared first subset | Independent expected outcomes; boundary/intermediate-failure, custody, SSH and other profile cases; unsupported cases explicit | G0; B002, B004, B005, B016 |
| S2 — first complete paths | One development candidate through admitted Core entries: scalar controls, ordering host procedure and a scoped mutable traversal | Match independent outputs/errors; reject overlap, readonly mutation, escaped loans and invalid host entries; preserve callback indices and owner outcomes | G1; B004, B007, B016 |
| S3 — agent authoring comparison | Familiar, compact and structured authoring across the delivered value/resource/concurrency subset | Target source and whole-task ratios near 0.50 against fair direct Core, with separate established-language baselines; retain success/repair/runtime costs | G2; B003, B010, B017 |
| S4 — modules and compiler budgets | Closed interfaces, deterministic diagnostics, invalidation and bounded generics/inference | Private/public edit tests, corrupt-cache rejection, cache/worker agreement and cold/warm CPU/RSS | G3; B006, B009, B010 |
| S5 — useful safe programs | Compositional records/sums/wrappers, scoped observations/linear results, admitted resource profiles and resource-aware lowering | Preserve SF/RP acceptance cases, cancellation/quiescence and partial initialization; review each Core/driver dependency | G4-G5; B002, B004, B007 |
| S6 — representation and size trials | Storage, sharing, specialization and optional backend/memory alternatives | Matched semantics/features, full retained-code attribution, useful-work measurements and compiler cost | G3-G5; B009, B013-B016 |
| S7 — application migration | Larger independently validated Defra components and full deployment comparisons | Pinned full/lean capability bundles, independent parity/FFI/migration/recovery tests and actual target execution | G6; B008, B011-B014 |

S2's development notation may evolve after S3; an experiment is not a syntax freeze. G0 and G1 have useful numeric-prototype evidence, not a completed Surface implementation. S5 adds features incrementally rather than delaying all validation until a broad language exists.

For S2, keep a small bounded scalar kernel and a fallible/owned-buffer fixture as controls. Follow the recovered joint handoff for the first real targets: one ordering procedure through `Vive.RustHost.compile` / `lake exe nativeRust export FILE PROCEDURE`, then one mutable traversal through the admitted Plan/callback contract. Preserve source mappings and positive/rejection fixtures. Coordinate with the Core/interop owners; this plan does not reserve their implementation paths. The general resource contract and a representative multi-family checking corpus must be evaluated before claiming syntax token wins for resource-heavy programs. Re-run the authoring gate when significant new source features change that burden.

## Acceptance and limits

Use the existing [24 requirements](../docs/vive/05-requirements.md) and [full evaluation protocol](../docs/vive/11-evaluation.md), augmented by the owner-directed roughly 0.50 token ratios against Core. The existing 0.80 whole-task hurdle against suitable established-language baselines is a separate comparison. A feature-equivalent Defra deployment targets at least 20% smaller footprint with at most 5% throughput regression. These are unachieved research targets requiring independent evidence.

Pin source, tools, workload, target, safety behavior, exports and dependencies. Count static/dynamic libraries, host runtimes, metadata and required sidecars. Keep fresh-input/first-call costs distinct from prepared-input steady state. Rust interoperability must eventually handle original host data without caller-visible repacking or cache rewrites, with checked lifetime/mutation contracts; current borrowed/renderer experiments do not establish that goal.

Stop or simplify when a candidate worsens agent success, needs weakened safety, hides dependencies, or offers no meaningful end-to-end benefit over improved tooling on an existing language. Keep the constrained-language/tooling alternative as a falsifier. Reuse optional libraries before expanding the language core.

Current Surface implementation status is **not started**. The next implementation task is S1, followed by S2. Read [PROGRESS.json](PROGRESS.json) before claiming work and update it after material changes.

## Maintained language reference

[Surface S0](spec/SPEC.md) and [Core C0](../core/spec/SPEC.md) now supply paired rule references and local HTML editions. The shared VC contract, reviewed source lock, grammar probe and public Core fixture harness are maintained under [docs/spec](../docs/spec/README.md). S0 is one concrete authoring candidate, not a production freeze. S1 has initial grammar/oracle/Core fixtures, while independent Surface semantic checking, broad resource cases and actual S2 source translation remain pending.
