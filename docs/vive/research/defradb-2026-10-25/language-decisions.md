# DefraDB-driven language decision ledger

Research decisions proposed on 2026-10-25; none is an implemented capability or a syntax freeze. This ledger supplements the [main study](../../19-defradb-language-design.md). It maps decisions to the existing [requirements](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/05-requirements.md?plain=1#L5) and [machine-readable registry](../../data/requirements.json), without changing their IDs, acceptance thresholds or statuses.

**Classification:** confirmation retains an existing design direction; refinement makes it concrete; revision changes a proposed mechanism; reprioritization changes the implementation order. “Acceptance” below is the experiment that would justify adopting a mechanism, not evidence that it passed. Stages refer to the main study: **0** unified implementation/FFI; **1** pure planner; **2** probe policy; **3** access-path planner; **4** execution operator; **5** stateful data; **6** runtime policy; **7** product migration.

## Implement the first callable component

### D01 — Connect the existing implementations before adding more isolated features

**Reprioritization. REQ-018, REQ-017, REQ-011, REQ-024. Stage 0.** The numeric frontend and checked System core do not yet form one structured-data compiler. The core's separate product/sum proof is not a record ABI. [S10] Build one checked path for records, sums, spans and callable functions; keep the C backend as the first lowering. Alternative: add more scalar bridge special cases, which is cheaper immediately but leaves ownership and data checking disconnected. Accept when Rust calls a checked structured-data function through generated declarations and both result arms preserve the declared owners. This moves integration ahead of breadth; it does not replace the existing G0–G2 numeric/authoring gates.

### D02 — Type the schema machinery, not every runtime schema

**Confirmation with a concrete constraint. REQ-018, REQ-010, REQ-024. Stages 0–1.** DefraDB's collections, field names, index definitions and schema versions are runtime data. [S4] Provide nominal records, closed alternatives and slices for their descriptors. Keep field/index/expression IDs as distinct semantic types with potentially shared physical layout. Alternative: generate types and specialized code for every collection; that risks schema-dependent code growth and invalidation. Accept when the same compiled planner handles unrelated schemas and a schema edit changes data rather than requiring a new generated planner. This confirms the earlier separation of semantic contracts from representation.

### D03 — Make arithmetic policy explicit in the common IR

**Refinement. REQ-018, REQ-001, REQ-015. Stages 0–1 and 5.** Current numeric code checks signed arithmetic; the System core computes on unsigned words. DefraDB additionally needs wrapping Int64 counters and particular float behavior. The index score's `10-i` underflow shows why widths alone are insufficient. [S4, S6, S10] Carry checked, modular or floating operation semantics into IR; range inference may remove checks only while preserving those semantics. Alternative: one default integer policy; simpler, but incompatible with at least one workload. Accept on boundary and intermediate-overflow fixtures across profiles, including wide indexes and counter merges. Do not choose a new scoring policy inside a faithful port.

The [numeric/search audit](numeric-search-workloads.md) adds concrete mixed-precision cases: f32 storage with f64 accumulation, f32 quantization tables, and separately specified training arithmetic. Preserve scalar/SIMD error bounds independently of exact score conventions and approximate-retrieval quality. This supports explicit operation policies and optional intrinsics, not one global fast-math mode.

### D04 — Preserve absent, null and null elements as different library values

**Refinement. REQ-001, REQ-018, REQ-015. Stages 1, 3 and 5.** A missing row slot, JSON null and a null array element have different query/encoding behavior. [S4, S6] The language supplies sums/products; the database library defines its `Value` and field-presence model. Alternative: universal nullable values; lower surface cost, but it collapses distinctions and creates codec-specific exceptions. Accept when indexed/full-scan queries and encoded roundtrips agree for missing fields, null fields, empty containers and null elements. No database-specific null semantics should be added to the core language.

### D05 — Do not assume every comparator is an equivalence or total order

**Refinement. REQ-018, REQ-001, REQ-015. Stages 1, 3 and 5.** Database comparison includes schema conversions, mixed numeric rules and error cases; query equality is not automatically a lawful hash-key relation. [S4, S6] Keep ordinary comparison separate from APIs that require equivalence, ordering or associative reduction laws. Alternative: one generic `Eq/Ord` used everywhere; convenient, but may authorize invalid rewrites and container assumptions. Accept when the planner preserves comparison errors, tie order and floating behavior, and optimization requiring stronger laws uses a qualified library implementation. Proof/validation obligations belong to the stronger abstraction, not every comparison call.

The [independent Float64 witness](independent-controls.md) now demonstrates nontransitive equality end to end and different results after indexing. An exact-key encoding cannot represent that relation by key equality. Covering ranges plus residual evaluation or a separately specified semantic correction are different designs; a generic equality trait must not hide this choice.

### D06 — Use one coarse, borrowed C-shaped call for the first port

**Confirmation made concrete. REQ-011, REQ-017, REQ-007. Stage 0.** Rust-owned `Vec`, `String`, trait objects and futures are not a portable ABI; the current scalar export mechanism is insufficient. [S3, S8, S10] Generate immutable input spans, explicit tags/lengths and a caller-owned result with index ordinals or stable IDs. Keep borrowed data live only for the call. Alternatives are whole-tree JSON serialization or per-node callbacks: simpler integration in some cases, but their packing/dispatch cost can dominate microsecond-scale planning. Accept by comparing direct Rust, Rust through the identical adapter, and Vive through it, with malformed representation and output-capacity cases checked at the boundary.

### D07 — Distinguish ownership, a borrow's lifetime and execution transfer

**Revision of an overly broad proposed restriction. REQ-007, REQ-009, REQ-011. Stages 0 and 4.** The earlier specification forbids mutable borrows transferring to another task; the checked core already models safe scoped disjoint views. [S4, V1] Permit a scoped exclusive loan only when its child cannot escape and the parent cannot reuse it before join; otherwise move ownership. For cursors, a row loan ends before advance/close. Alternative: always copy or transfer the whole buffer; easier checking, more copying or less concurrency. Accept with use-after-next/close/parent-reuse rejection and admitted disjoint-child cases, then native tests of the corresponding backing identities.

### D08 — Extend the public interface manifest beyond numeric types

**Confirmation. REQ-011, REQ-019, REQ-020, REQ-018. Stage 0.** Existing domain manifests expose numeric contracts; real embedding needs layout, allocator, ownership, failure, callback, thread and unwind information. [S8, S10] Publish one closed callable contract and derive C/Rust declarations from it. Include `may_block`, transfer/share/local requirements and imports; do not expose arbitrary compiler internals. Alternative: handwritten wrappers, initially cheaper but easy to drift. Accept when a changed public layout/effect/ownership contract invalidates its users while an unrelated private edit does not. Fingerprints are interface identifiers, not proof that a foreign implementation obeys the contract.

## Preserve effects and resource protocols

### D09 — Preserve partial responses and recoverable errors

**Refinement. REQ-001, REQ-011, REQ-018, REQ-007. Stages 0 and 4.** DefraDB can return data with errors; a worker catching Rust panics cannot catch a native trap that terminates the process. [S4, S8] Add ordinary typed results and response records; expected validation/budget failures must use them. Keep traps a separate declared boundary with no cleanup promise. Alternative: map all failures to exceptions or abort; compact internally but incompatible with host survival and partial results. Accept with unchanged response data/error structure and a live host after invalid-query tests. No universal language-level GraphQL error type is needed.

### D10 — Make terminal obligations and error precedence library-owned

**Revision of a universal mechanism. REQ-008, REQ-007, REQ-011. Stage 4.** The provisional spec mandates combined cleanup errors; the Rust plan driver preserves a primary body error over secondary close failure. Tasks, commits and services also have different drop behavior. [S5, V2] The core should track that an obligation is retained, transferred or settled; the library should specify cleanup/error precedence and an owned pending outcome. Alternative: one mandatory async-drop/`CleanupError` policy; simpler surface, but it changes existing APIs. Accept on normal/error/early/cancel paths, preserving primary errors while reporting secondary failures through the declared channel. REQ-008's bounded local cleanup must not become a false promise of bounded remote completion.

Settlement must not be inferred from handle absence. A submitted attempt, decided commit, visibility receipt and observed result are distinct states; a ticket can still settle as conflict/failure. Retry requires a definitive negative excluding future late application. The [pinned settlement trace](regolith-boundary.md) sharpens the library obligation that the existing modeled interface assumes.

### D11 — Separate effect permission from replay permission

**Refinement. REQ-018, REQ-007, REQ-009. Stages 2 and 5.** A nominal read may migrate data; a transaction closure can retry; remote inputs and randomized encryption cannot be blindly reevaluated. [S4, S6, S7] Keep finite capabilities, but give retryable library operations an explicit prepared-input/replay contract. Distinguish snapshot reads, deciding transactions and unvalidated hints in library APIs. Alternative: infer replayability from `read` or absence of network syntax; insufficient when callbacks hide effects. Accept when a scripted retry preserves intended prepared inputs, redraws nothing it must preserve, and repeats only declared operations. These protocols do not require built-in database transaction syntax.

### D12 — Keep local, transferable and shareable state distinct

**Refinement. REQ-009, REQ-011, REQ-012. Stages 0 and 4.** `PlanNode` is exclusively mutable and need not be `Sync`; native and browser futures have different transfer requirements. [S2, S4] Model “may move to another worker,” “may be concurrently shared,” and “must stay local” as separate interface properties. Alternative: make all async state thread-safe; reduces distinctions but adds locks/atomics and rejects browser-local implementations. Accept when a request can move before constructing local state, while a borrowed/local cursor cannot escape its executor. The synchronous planner requires neither a universal Send rule nor its own thread pool.

### D13 — Port scheduler policy as a transition function

**Reprioritization. REQ-009, REQ-010, REQ-021, REQ-024. Stages 2 and 6.** Index estimation has a useful bounded policy; worker placement, query execution and storage scheduling are separate mechanisms. [S2, S3] Let Vive choose the next index/cap from explicit state and observations while Rust performs the I/O. Alternative: port the worker runtime first; much larger lifecycle surface without proving language benefit. Accept identical probe order/caps and completion/unavailable outcomes on scripted traces, followed by real query equivalence. Request placement alone or a scalar `argmin` is not a substantive planner port.

### D14 — Express ordering and retained-byte budgets in concurrency libraries

**Refinement. REQ-009, REQ-021, REQ-001. Stages 4 and 6.** Authorization runs bounded checks concurrently while retaining source order; a job count alone does not bound documents, snapshots or Wasm instances retained. [S5] Provide distinct ordered/unordered combinators and explicit admission budgets for jobs and retained resources. Alternative: one generic stream/executor abstraction; smaller API but hides semantic and memory differences. Accept stable query ordering under permuted completion schedules, bounded retained memory under slow consumers, and no stranded permits after cancellation. These are library policies with ownership support, not mandatory scheduling semantics for all programs.

## Keep deployment and compiler costs explicit

### D15 — Use arenas and explicit sharing without selecting a mandatory collector

**Confirmation. REQ-007, REQ-010, REQ-021, REQ-024. Stages 1–4.** Plans are short-lived graphs; rows may be retained by sorts, groups and pending checks. [S4] Start with one plan arena, typed handles and explicit shared immutable payloads where measured useful. Keep cursor views separate from owned rows. Alternatives: one allocation per node or global reference counting/GC. Their costs differ in fragmentation, retention, atomic traffic and cleanup complexity. Accept by comparing useful-query allocation/peak-memory behavior, not empty-program size, while preserving early-exit cleanup and every allowed retained reference. Arena lifetime must not retain unrelated large buffers.

### D16 — Share generic bodies by representation and operations, under a budget

**Confirmation. REQ-014, REQ-021, REQ-024, REQ-018. Stages 0–7.** Repeated drop/sort/task bodies are a plausible cost source; existing erased-tree proofs do not implement a sharing ABI or predict removable bytes. [S9, S10] Keep dictionaries/layout descriptors explicit and specialize measured hot cases. Alternative: full monomorphization or universal dynamic dispatch. Accept only on matched exports/functionality with code, data, dictionaries, relocations and runtime cost counted. Preserve destructor, comparator and failure behavior; do not specialize per runtime schema. A successful planner component may grow the host until old roots are removed.

### D17 — Share semantics across targets, not raw pointers or capability promises

**Confirmation. REQ-012, REQ-013, REQ-011, REQ-014. Stages 0 and 7.** Native, browser Wasm and WASI have different memory, scheduling, storage and durability adapters. [S8] Define one semantic component contract with separately generated physical interfaces and explicit target-capability bundles. Alternatives: lowest-common-denominator runtime or platform-specific forks. Accept the same pure fixtures on native/Wasm, then actual capability tests for each declared bundle, including persistence/shutdown. Cross-compilation is not execution evidence; a bare kernel is not a browser database; C pointer identity cannot pass directly into separate Wasm linear memory.

The [Lens audit](plugin-sandbox.md) provides a separate plugin-authoring milestone with a concrete wasm32 stream ABI. A safe source language does not replace its host's validation, fuel, memory and admission limits. Keep that runtime optional in lean profiles and count it when migration plugins are included.

### D18 — Bound compiler work and keep the agent pilot connected to real edits

**Confirmation with an expanded corpus. REQ-004, REQ-005, REQ-006, REQ-002, REQ-003, REQ-019, REQ-023. Stages 0–3.** Closed numeric interfaces are implemented, but incremental/parallel application checking and agent cost remain unproven. [S10, V3] Use local inference and closed public summaries; invalidate on range, effect, ownership or layout changes. Add planner edits involving partial estimates, borrowed inputs, residual filters and error propagation to held-out familiar/compact/structured authoring tasks. Alternatives: whole-program inference or changing syntax first. Accept deterministic checking plus improved complete-task cost, counting interface teaching, retrieval, diagnostics, repair and compilation. Keep language correctness independent of model success.

## What actually changes the prior plan

The study chiefly **confirms** ownership, explicit semantic/representation boundaries, optional runtimes and auditable interop. It adds concrete workload constraints rather than selecting new punctuation.

The changes requiring an explicit design decision are D01/D13's implementation order, D07's replacement of the blanket cross-task mutable-borrow restriction with scoped exclusive lending, and D10's replacement of universal cleanup/error precedence with typed library policies. D03/D04/D05/D11/D12/D14 sharpen contracts whose consequences are now visible in real code. None automatically modifies the existing requirement registry.

Do not mark REQ-015 complete from stages 0–6. Its full-parity and improvement thresholds remain provisional and unrun. REQ-016 and REQ-022 are research-coverage and documentation-delivery requirements, respectively; they are not semantic justifications for these language mechanisms and were deliberately not attached to unrelated entries. Maintain source pins and feature bundles under REQ-020 throughout the staged work.

## Evidence locators

- **S2:** [study §2, architecture and scheduler distinctions](../../19-defradb-language-design.md).
- **S3:** [study §3, first port and probe policy](../../19-defradb-language-design.md).
- **S4:** [study §4, data, borrowing, errors and effects](../../19-defradb-language-design.md), with pinned source links and the [full Rust planner memo](rust-planner.md).
- **S5:** [study §5, distinct resource and concurrency contracts](../../19-defradb-language-design.md).
- **S6:** [study §6, storage, canonical bytes and arithmetic](../../19-defradb-language-design.md).
- **S7:** [study §7, request authority and distributed responsibility](../../19-defradb-language-design.md).
- **S8:** [study §8, FFI and portability](../../19-defradb-language-design.md).
- **S9:** [study §9, footprint and measurement limits](../../19-defradb-language-design.md).
- **S10:** [study §10, current implementation](../../19-defradb-language-design.md), and the [source-backed capability audit](vive-gap-analysis.md).
- **V1:** [proposed cross-task borrow restriction](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/06-language-specification.md?plain=1#L105); [core disjoint-view model](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Memory.lean#L13).
- **V2:** [proposed cleanup policy](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/06-language-specification.md?plain=1#L111); [existing Rust primary-error precedence](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/plan_drive.rs#L8-L28).
- **V3:** [first-principles agent and compiler gates](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/17-first-principles.md?plain=1#L109).
