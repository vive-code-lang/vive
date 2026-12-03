# Does DefraDB justify a new language? Three counterfactuals

Research synthesis, 2026-10-25. This is an evaluation proposal grounded in the pinned source inspection, not a measured comparison of three implementations. Rust source: `76e33a06a85d4e5108a59f2aac92070df70e51de`; Go source: `a19570c8200a4e4d98fb572183157e828379cb98`; Vive context: `24c01c056e8c6a5c406d775234351200fd46a930`.

**Recommendation:** keep restricted Rust with generated interfaces as the mandatory control; test a small native Vive planning component against it; do not make a managed runtime mandatory on the evidence available. The language earns its place if a coherent set of checked semantics materially improves successful development or deployment under equal functionality. Reimplementing an optimization already available in Rust is useful engineering, but is not evidence that a new language was necessary.

## 1. Which observations require semantics, and which do not?

The repositories expose several different problems that should not be collapsed into one language argument.

| Observation | What must be preserved | Smallest plausible remedy |
| --- | --- | --- |
| Default features retain networking, Lens and other large components | Product capability and errors when a capability is absent | Package boundaries, resolved feature manifests, link-root policy |
| Generic destruction/sort/task wrappers occupy significant historical code | Layout, destruction order, comparator and failure behavior | Shared library bodies or compiler sharing policy |
| Query operators clone nested values and sometimes buffer all input | Ownership, row lifetime, ordering and algorithmic memory needs | Better data/iterator interfaces, arenas, move-out or batch processing |
| A stream needs asynchronous close, including early termination | Deferred effects complete or reach an explicit terminal outcome | A resource protocol, statically enforced where possible |
| Native tasks cross threads but execute local non-shareable state | Construction, movement and execution have distinct permissions | Ownership/thread-effect contracts and an appropriate scheduler library |
| Canonical bytes determine document IDs | Exact representation, numeric conversion, ordering and codec behavior | Typed codecs plus explicit semantic/representation contracts |
| Agents must understand large APIs and repair changes | Stable meanings, bounded diagnostics and relevant context | Generated API summaries, semantic editing and measured authoring support |

The first three are not inherently new source-language semantics. Rust already has boxed plan interfaces, owned values, target-specific bounds and feature gates. The fourth and fifth can benefit from a more uniform type-and-effect system, but their implementations still need a correct runtime. The last two require precise contracts; they do not require novel punctuation. [Plan lifetime and bounds](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/traits.rs#L16-L66), [stream close obligation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/doc_stream.rs#L29-L38).

## 2. Counterfactual A: restricted Rust plus generated interfaces

This is a serious candidate, not an intentionally weak baseline. Give it the same architectural cleanup and agent tools proposed for Vive: a small stable planner facade, generated ownership/layout declarations, compact API summaries, named semantic newtypes, explicit checked or wrapping operations, request-scoped allocation, structured errors, deterministic build inputs and constrained specialization.

It can retain Regolith, canonical codecs, the query executor, Tokio at the edge, the worker pool and the existing compatibility tests. Rust already distinguishes a cross-thread `FnOnce` constructor from the non-`Send` future constructed on its owner worker. A wrapper library can expose that distinction without asking application code to understand the entire scheduler. [Actual job representation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/shared.rs#L26-L84).

Likewise, Rust can use descriptor-driven shared algorithms. Vive's historical 64-layout experiment measured 1,896 bytes for shared candidate code and 1,920 for a tuned shared Rust control; the much larger 9,104-byte control fully specialized the layouts. This is evidence for a policy choice, not a special ability unavailable to Rust. [Experiment and qualifications](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/14-size-optimization.md?plain=1#L54).

This path has the lowest integration and ecosystem replacement cost. A planner port can instead become a well-encapsulated Rust module, and the work still improves DefraDB if Vive later proves unattractive. Generated agent-facing APIs can hide irrelevant implementation detail without creating a second parser, checker and backend.

Its limitation is uniform enforcement. Rust's ownership rules do not automatically express every application protocol. The stream API says callers must await close, while ordinary `Drop` cannot do so. Typestate wrappers and restricted entry points can encode substantial protocol structure, but safe Rust also permits intentional leaks and does not by itself prove that arbitrary control flow performs an asynchronous terminal action. Adding a custom whole-program protocol checker may solve this, but that checker is then part of the new language/tooling cost. The honest comparison is where that extra analysis belongs, not whether Rust can express the runtime behavior.

A also inherits Rust's compiler and diagnostic behavior. If a generated facade still forces agents to repair distant lifetime/trait errors, a different semantic core may be worthwhile. That is a hypothesis for the authoring trial; source familiarity alone does not settle it.

## 3. Counterfactual B: native checked Vive core with a Rust host

The strongest B is deliberately narrow. Let Rust receive GraphQL, own validated database/schema state, schedule execution and manage storage. Pass a compact planning request into native Vive and receive an owned plan description or index decision. Avoid per-row calls and opaque reconstruction of Rust `Vec`, enums or trait objects. One interface specifies physical layout, ownership, failure behavior and validity duration.

The potential semantic advantages are compositional:

- A procedure can declare resource-state transformations for success and failure, making an omitted or duplicated terminal operation a rejected program rather than a library convention.
- Value meaning can be separated from storage representation: document offsets, limits and wrapping CRDT counters need not acquire semantics accidentally from machine width.
- Public effect and representation summaries can be closed and small, while local inference removes repeated internal declarations.
- A checked intermediate representation can give optimization and backend policies a stable semantic target, including safe sharing and elimination of redundant checks.

Those are reasons to investigate a language. They are not implemented end-to-end capabilities today. The numeric frontend has domains and monomorphic inference but still uses signed-64-bit transport and does not implement full records, effects or resources. The independent systems core proves invariants for its modeled machine; its C renderer, host adapters, compiler and hardware remain trusted. The two implementations are not yet one production compiler. [Frontend boundary](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/18-domain-frontend.md?plain=1#L3), [systems-core scope](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/DESIGN.md?plain=1#L107).

The resource theorem should not be sold as general liveness. Preserving resources on finite accepted executions is distinct from proving that a peer responds, a future is polled again, or every program terminates without deadlock. For DefraDB, cancellation after a transaction may require an explicit unknown-outcome/reconciliation state. A new language cannot turn a missing network acknowledgement into proof of rollback.

B also creates costs A avoids: a second toolchain, Rust adapters, duplicated representations, conversion code, new diagnostics, and a larger trusted integration boundary. A pure planner may finish in a few microseconds, so an elaborate serialization bridge can cost more than planning. Current upstream planner medians are approximately 1.2–5.5 microseconds, with the aggregate timing record marked contaminated. Treat that range as a reason to measure bridge overhead, not as a precise performance budget. [Current evidence](current-ci-metrics.json).

The native component must preserve the host's failure contract. Existing FFI catches Rust panics and returns errors; compiling everything with abort semantics to remove unwind metadata would change host survival. If Vive uses explicit error returns, its calls into Rust still need a panic boundary. [FFI contract](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/lib.rs#L124-L147).

## 4. Counterfactual C: mandatory managed runtime, GC or VM

A managed heap is worth testing for graph-heavy application code. Automatic reclamation, shared immutable objects and compact bytecode could reduce some ownership ceremony or native-code duplication. A runtime shared by a large application can amortize costs that dominate a tiny kernel. These are possible advantages, not demonstrated outcomes in this study.

It does not remove the central resource problem. Garbage collection answers whether memory is still reachable; database streams, transaction outcomes, filesystem handles, subscriptions and foreign callbacks need explicit lifecycle rules. A finalizer is not equivalent to an awaited close or committed transaction. Native Rust objects also need stable handles, roots, pinning or copying when accessed from a moving heap.

Nor does GC itself eliminate the query engine's cloning. `OrderByNode` copies nested document values into its buffer and again into its current output. Changing the heap would leave those copies unless data ownership and operator APIs also change. Unsorted ORDER BY can still need all relevant rows regardless of reclamation strategy. [Concrete buffering and copies](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/orderby.rs#L298-L341).

A mandatory VM introduces an additional fixed footprint and execution boundary for a component whose native host already exists. It may also introduce collectors, stack maps, barriers, native roots and another scheduling integration. Whether these costs improve or worsen total footprint, allocation throughput and tail latency must be measured. They cannot be inferred from “managed” or “native” labels.

An optional managed-data library or runtime mode is a less committal experiment than making every Vive component depend on it. If C wins whole-agent task success and full-application deployment under matched constraints, adopt the result. If it only helps one layer, keep it at that layer. DefraDB provides no evidence that a mandatory VM should be the foundation of the first planner port.

## 5. Why Go-to-Rust is not a clean language experiment

The implementations differ in storage engines, dependency versions, algorithms, target adapters, product features and build metadata. Go's lock includes Badger/corekv and Wasmtime-Go v35; Rust uses Regolith and locked Wasmtime 49.0.4. These are not interchangeable controlled variables. [Go dependencies](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/go.mod#L5-L79), [Go Wasmtime](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/go.mod#L152), [Rust storage](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/Cargo.toml#L13-L20).

Historical Go file size dropped from 281,161,648 to 196,310,904 bytes simply by stripping metadata, with the executable-section size unchanged. Current Rust CI reports a 60,409,504-byte default CLI; its published release workflow instead selects `release-full`. A large ratio among these files cannot isolate garbage collection, syntax, monomorphization or language quality. [Historical controls](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/15-defra-baselines.md?plain=1#L18), [current bundle scopes](footprint-performance.md).

Separate two comparisons: product migration asks whether a complete feature-equivalent port is better; language evaluation asks what changes when the algorithm, layout, capabilities, runtime services and failure semantics are held constant. Both matter, but they answer different questions.

## 6. Experiments that can change the decision

Follow Vive's existing G0–G2 order before freezing a general language. [Gate definitions](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/17-first-principles.md?plain=1#L135).

**G0: one semantic oracle.** Freeze representative planner inputs, missing/null behavior, integer boundaries, ordering, errors and capability constraints. Include early close, cancellation and foreign-input failures where the slice touches them. A candidate that changes these behaviors fails before performance is considered.

**G1: equalized implementations.** Implement the same small planner/index-selection operation in A and B, with the same algorithm and compact ABI. Measure direct Rust, Rust through the ABI, and Vive through the ABI. Count linked bytes actually removed and added, bridge allocation/copies, compiler work, peak memory and request latency. Evaluate C on the same data shape only if it can retain the same failure and foreign-lifetime contracts. Keep a separate product-level experiment for improved algorithms.

**G2: held-out agent tasks.** Give A and B equally good API summaries and editing tools. Compare familiar text, compact text and structured edits without changing the semantic library underneath them. Hold models, task information, attempts and budgets constant. Count teaching material, retrieval, diagnostics and repairs as well as generated source. Measure independent test success and time to accepted changes. Include maintenance tasks such as adding a predicate, changing a representation and fixing cancellation; parsing a toy example is insufficient. [Pilot protocol](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/17-first-principles.md?plain=1#L151).

Predeclare practical acceptance margins from the target product. Report the frontier of correctness, successful-task cost, deployment, latency and maintenance burden; do not compress them into an arbitrary weighted score.

## 7. Stop or change-course criteria

- If B's advantage disappears when A receives the same representation, shared bodies and generated interfaces, adopt those improvements in Rust. Do not relabel an architectural win as a language win.
- If compact syntax reduces output but increases total repair/retrieval cost or lowers independently tested success, change the surface or keep familiar syntax.
- If the bridge dominates small queries, reduce crossings and representation conversions; if that cannot be done without moving the whole executor, reconsider the extraction boundary before enlarging the rewrite.
- If B cannot state and preserve foreign lifetimes, panic behavior and resource outcomes, keep it out of live database paths while those contracts are repaired.
- If a managed runtime misses the target's deployment, memory or tail-latency constraints, stop making it mandatory; retain a targeted mode only where measured gains justify it.
- If no important task or guarantee improves enough to repay a second compiler and ecosystem boundary, continue Vive as a focused research/verification tool instead of committing to a general replacement language.

The strongest positive result would be a small checked core that prevents recurring protocol mistakes, improves held-out agent maintenance, and compiles to compact native components without forcing a second application runtime. The strongest negative result would be equally reliable, equally small Rust after adopting the same contracts and policies. Both outcomes would be useful progress toward the user's goals.
