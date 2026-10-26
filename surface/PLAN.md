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

## Semantic contracts before notation

Separate a value's meaning, legal-value contract and physical representation. The leading experiment is domain-directed inference: state reusable contracts at API/schema boundaries, infer routine locals and private signatures, and keep exported interfaces closed and inspectable. A shorter spelling for a machine integer is not the design experiment.

Specify checked bounded arithmetic, explicit modular behavior, exact integers and approximate floating families independently. Keep semantic bounds separate from optimizer range facts. Preserve intermediate failures, evaluation order, narrowing checks and failure observability across development, size and speed profiles. Do not introduce a hidden multiprecision allocator merely because a value lacks an annotation. Underconstrained defaults, exact-integer fallback and precision policies remain experiments.

Wire formats, foreign calls, packed storage, tensors and hardware still need explicit layout/precision contracts. Inferred compact storage may change representation only while preserving the declared value semantics. Current Core word operations cannot silently stand in for every signed, exact or floating Surface operation.

Build a canonical contract corpus covering negative values, zero, boundaries, division/remainder signs, intermediate overflow, narrowing, wrapping, shifts, NaNs, signed zero and serialization. Start implementation with a declared subset and reject unsupported behavior explicitly.

## Safety and feature placement

Preserve Core ownership and resource transitions through every success, failure, branch, call and task boundary. Memory reclamation and remote protocol completion are different obligations. Test partial initialization, early returns, cancellation and fallible cleanup. SSH remains a required resource case study; supported protocol outcomes and external assumptions must be explicit.

Infer routine moves, borrows and effects only when unambiguous. Public ownership, escape, capability, error and layout contracts must remain auditable. Scoped exclusive lending and library-specific cleanup-error policies are research directions that require agreement with Core, not completed Surface features. Database epsilon predicates must not silently become language or key equality.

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
| S1 — semantic baseline | Versioned differential contract corpus and declared first subset | Independent expected values/errors; boundary and intermediate-failure cases; unsupported cases explicit | G0; B004, B005, B016 |
| S2 — first complete path | One development syntax candidate parsed, checked and lowered to Core | Core accepts emitted source; reference/native outputs and failures match independent expectations; invalid ownership/host entries rejected | G1; B004, B016 |
| S3 — agent authoring comparison | Familiar, compact and structured authoring experiments | Held-out paired tasks, separate parse/type/test rates, total context/repair tokens and latency; no silent repair | G2; B003, B010, B017 |
| S4 — modules and compiler budgets | Closed interfaces, deterministic diagnostics, invalidation and bounded generics/inference | Private/public edit tests, corrupt-cache rejection, cache/worker agreement and cold/warm CPU/RSS | G3; B006, B009, B010 |
| S5 — useful safe programs | Records/unions/results/spans, collection use and resource-aware lowering in a deliberately staged subset | Positive/negative programs plus error/cancel/partial-init outcomes; review each new Core dependency | G4-G5; B002, B004, B007 |
| S6 — representation and size trials | Storage, sharing, specialization and optional backend/memory alternatives | Matched semantics/features, full retained-code attribution, useful-work measurements and compiler cost | G3-G5; B009, B013-B016 |
| S7 — application migration | Larger independently validated Defra components and full deployment comparisons | Pinned full/lean capability bundles, independent parity/FFI/migration/recovery tests and actual target execution | G6; B008, B011-B014 |

S2's development notation may evolve after S3; an experiment is not a syntax freeze. G0 and G1 have useful numeric-prototype evidence, not a completed Surface implementation. S5 adds features incrementally rather than delaying all validation until a broad language exists.

For S2, choose a small bounded scalar kernel with a loop and helper, then an explicitly fallible/owned-buffer example. Keep its independent expected behavior and generated Core source as fixtures. Reuse the numeric kernel and current Core examples as controls. The ordering pilot is an available integration target, not permission to overlap Jeff's active interop implementation.

## Acceptance and limits

Use the existing [24 requirements](../docs/vive/05-requirements.md) and [full evaluation protocol](../docs/vive/11-evaluation.md). Existing provisional hurdles include median whole-task tokens at most 80% of the strongest baseline and a feature-equivalent Defra deployment at least 20% smaller with at most 5% throughput regression. These are research targets requiring calibration and independent evidence, not achieved results or promises.

Pin source, tools, workload, target, safety behavior, exports and dependencies. Count static/dynamic libraries, host runtimes, metadata and required sidecars. Keep fresh-input/first-call costs distinct from prepared-input steady state. Rust interoperability must eventually handle original host data without caller-visible repacking or cache rewrites, with checked lifetime/mutation contracts; current borrowed/renderer experiments do not establish that goal.

Stop or simplify when a candidate worsens agent success, needs weakened safety, hides dependencies, or offers no meaningful end-to-end benefit over improved tooling on an existing language. Keep the constrained-language/tooling alternative as a falsifier. Reuse optional libraries before expanding the language core.

Current Surface implementation status is **not started**. The next implementation task is S1, followed by S2. Read [PROGRESS.json](PROGRESS.json) before claiming work and update it after material changes.
