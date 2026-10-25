# First principles: design for agents, account for every cost

Revision 0.2 design review, 2026-10-25. The owner explicitly reopened language decisions, including numeric types, rather than accepting the arithmetic prototype as the future language. This review supersedes the assumption that familiar syntax or a default `i64` should define Vive's final design. It does not implement a new full compiler. The existing executable subset remains a differential control.

Development update: the [first numeric-domain frontend milestone](18-domain-frontend.md) now implements declared domains, monomorphic local/private inference, guarded native/Wasm lowering and API fingerprints. Its numeric transport is still signed 64-bit; the wider design, storage inference and held-out agent evaluation remain open.

## Start with the job, not an inherited language

The product is a reliable way for an agent to produce and maintain correct, efficient software. The optimization unit is a completed task, including specification retrieval, generation, checking, repair, compilation, execution and later edits. Human readability is not a primary source-language objective. It remains useful when it improves agent transfer, diagnosis or review, and the browser documentation must still be readable.

Minimize a vector of costs under explicit correctness and capability constraints: total agent tokens and generation latency; time to useful compiler feedback; clean and incremental compile CPU/RSS; complete deployment bytes; startup/RSS; useful-work throughput and tail latency. Publish the Pareto frontier. Do not combine these into a convenient arbitrary score, or declare a tiny kernel the universal winner.

Hard constraints come first: identical observable numeric behavior across optimization profiles; no safe undefined behavior; resource ownership and cancellation rules; declared external capabilities; reproducible interfaces; and independent workload correctness. A feature belongs in the core only when it earns its teaching, implementation, verification and retained-code costs.

Rust, Mojo, Python and C++ define important competing workloads, not one homogeneous baseline. Start with equivalent scalar/codec/container work; add Python-style data tasks and tensor/GPU work with the actual runtime, drivers and libraries counted. A shared goal of replacing their use cases is not evidence that Vive already does so.

### Four replacement tracks

| Track | Capabilities the plan must eventually cover | Fair comparison boundary |
| --- | --- | --- |
| Rust workloads | Native services, async I/O, safe low-level data, resource protocols and embedding | Same checks, features, concurrency limits, libraries and failure/recovery behavior |
| C++ workloads | Numeric/real-time kernels, explicit layout, library/ABI integration and controlled allocation | Same precision, vectorization, algorithm and hardware; no missing unwind/debug/interop capability hidden as savings |
| Python workloads | Data transformation, scripting, heterogeneous external data, library reuse and fast iteration | Separate native implementations from a Python bridge; count interpreter/packages whenever the bridge is required |
| Mojo workloads | CPU tensor kernels, explicit precision/layout, GPU kernels and device coordination | Same device, dtype, kernels, accuracy and driver/runtime deployment; unavailable devices are unrun, not unsupported-by-design wins |

A small static core can serve these through optional capability libraries and target adapters. It cannot replace their ecosystems merely by parsing their examples. Add integration fixtures and realistic projects to each track, with explicit supported/unsupported capabilities. GPU and broader host support follow dedicated target gates; they are part of the long-term plan rather than implemented MVP claims.

## The numeric question has three separate layers

1. **Meaning:** integer arithmetic, modular bits, approximate floating computation, exact decimal or a domain-specific quantity.
2. **Contract:** legal values, failure policy, units when relevant, precision, serialization and public API behavior.
3. **Representation:** registers, packed fields, alignment, vector lanes, boxing or a multiprecision library.

Writing `Int` instead of `i64` changes no generated code by itself. Conversely, an inferred small representation must not change the legal values or overflow behavior of the program. Wire formats and foreign ABIs still require physical representations, even when ordinary source does not spell them.

The current prototype chose `i64` to obtain a small, independently testable cross-language ABI. That choice is justified for the experiment. It is insufficient justification for the final source model.

### Recommended candidate: domains first, representation behind the boundary

Use bounded semantic domains, named once by an API, schema or application, and infer ordinary local annotations from those contracts. A numeric literal starts as an exact compile-time value. Arithmetic chooses a semantic family from its operands and context; it does not guess from the target CPU. Distinct domains may share a representation while still rejecting a nonsensical operation, such as silently mixing a byte offset and a document identifier.

Treat a bare integer-family marker as an inference variable until a concrete domain is known, not an instruction to box every number. Private functions can infer constrained signatures; exported interfaces publish a closed semantic contract. The interface manifest records the inferred result in a canonical form so downstream modules never need whole-program inference. The first implementation uses bidirectional local inference and bounded rank-1 generalization, not arbitrary dependent-type search.

For bounded arithmetic, retain an explicit arithmetic domain and failure policy. Ordinary `+`, `-` and `*` operate in that resolved domain and keep checked failure semantics; narrowing an internal storage class must preserve those outcomes. An inferred expression temporary may widen only when that is part of the specified expression semantics. Do not silently reinterpret `(a+b)-b` using arbitrary-precision mathematics when the specified intermediate addition can fail.

The candidate separates a value's semantic interval from a more precise optimizer fact. For example, a channel contract permits 0 through 255. A branch may establish that a particular channel is at most 10. That fact can remove a redundant check, but it does not make the API reject values 11 through 255 or rewrite its serialized layout. Relational facts and loops must never be assumed from a few observed executions.

At a real machine boundary, the adapter supplies the layout: a codec may require an unsigned octet, a foreign function may require signed 64-bit two's-complement, and a tensor kernel may require a particular floating format. These constraints enter inference once at the boundary. Physical storage remains inspectable in compiler output and the ABI manifest. A pointer-sized index cannot become a portable wire type by accident.

Multiprecision integers are an explicit semantic facility. If a result exceeds available bounded layouts, the checker must request an exact/wide contract or another explicit policy, not silently attach an allocator and bigint runtime to an unrelated kernel. Exact integers may use a small-value fast path, but the required fallback code and allocation effects still count. Modular counters use an explicit wrapping contract, as the current Defra primitive already does.

Do not make an annotation-free toy impossible just to avoid a fallback. If inference remains underconstrained, compare a versioned portable bounded default against a targeted boundary diagnostic in the agent pilot. Rust's fallback history specifically records the problem with small examples and tests. The winning choice must minimize successful-task cost, including repair. [Rust RFC 212](https://rust-lang.github.io/rfcs/0212-restore-int-fallback.html).

### Three numeric candidates must face the same tests

| Candidate | Agent-facing benefit | Cost or failure mode | Status |
| --- | --- | --- | --- |
| Fixed-width bounded control | Straightforward checking, existing compiler and FFI controls | Repeated width choices and width-oriented APIs | Executable control today |
| Domain-directed inference | Constraints and representations written at meaningful boundaries; fewer repeated decisions | Ambiguity, range diagnostics and analysis budget need evidence | Recommended next prototype |
| Exact integers by default | Simple mathematical behavior and fewer overflow decisions | Runtime fallback, allocation, division and codec conversion costs can retain more code | Competing experiment, not the automatic default |

Python documents unlimited-precision integers; Zig documents arbitrary bit-width types and compile-time integer values. They demonstrate different useful mechanisms, not proof that combining them yields a smaller runtime. [Python numeric semantics](https://docs.python.org/3/builtins/stdtypes.html#numeric-types-int-float-complex), [Zig primitive types](https://ziglang.org/documentation/master/#Primitive-Types).

The [executable domain probe](results/numeric-domains.json), produced by `experiments/numeric_domains.py`, verifies elementary interval propagation against exhaustive concrete operations and selects illustrative storage classes. It demonstrates separation of range and storage. It does not implement source inference, prove loop invariants, emit native code or measure binary savings. In particular, the arithmetic probe's interval widening is a candidate expression policy, not a change to current Vive checked arithmetic.

### Floating-point and numeric edge cases are core decisions

Keep integer division and approximate division distinguishable by resolved operand family. Specify truncation, remainder sign, zero division, signed minimum division, shifts and conversion errors before syntax freezes. Floating inputs inherit an explicit precision/rounding contract from the API or kernel. Never promise an exact mathematical real as a free substitute for a hardware float. Decimal money, complex values and tensors are optional numeric libraries with their own contracts.

GPU throughput, reproducible reductions, NaN behavior, signed zero, subnormal handling and fused operations can conflict. Provide a strict portable contract and an explicitly opted-in relaxed kernel contract; verify and report each separately. Precision and relaxed math must never change just because the optimizer selected a speed profile. A lower-precision storage decision is a semantic conversion requiring a proved or declared accuracy bound.

## Reopen the whole architecture, not only type names

| Decision | First-principles choice for the next candidate | Main cost and falsification test |
| --- | --- | --- |
| Source grammar | One small unambiguous grammar and one canonical spelling per operation; compare familiar text, compact text and structured edits | Novel syntax may cost more teaching and repair than it saves; use held-out tasks |
| Semicolons/braces/indentation | Treat all three as experimental encodings, not identity features | Compare first-pass parsing and total task cost under whitespace mutations and long edits |
| Type annotations | Infer local value types; publish closed contracts at reusable boundaries | Measure annotations removed, ambiguity repairs, exported inference invalidation and check CPU |
| Numeric semantics | Domain-directed inference with explicit exact/modular/approximate policies | No optimization-dependent results or automatic bigint roots; evaluate three controls above |
| Ownership syntax | Infer routine moves/borrows when unambiguous; explicit transfer and escape contracts at sharing, FFI and resource boundaries | Borrow inference can produce remote errors or aliasing bugs; test counterexamples before reducing syntax |
| Memory management | Unique ownership/arenas for the baseline; compare explicit sharing and reuse-aware reference counting in ordinary data code | Count increments, atomic traffic, cycle policy, allocations and retained runtime; do not infer resource completion from reclamation |
| External resources | Model terminal obligations separately from memory ownership | Error, cancellation and partial-init tests must expose abandoned or double-finalized resources |
| Effects | Infer internal finite effects; require stable public capability summaries | No dynamic effect handler runtime by default; compare summary tokens and check complexity |
| Errors | Closed, composable result alternatives and declared propagation; no profile-dependent exceptions | Count branches, error type growth, conversion boilerplate and cleanup correctness |
| Generics | Share by compatible representation and operation contracts; specialize only under a measured budget | Include dictionaries, drop metadata, indirect calls, code-size growth and useful-work speed |
| Metaprogramming | Typed, bounded compiler facilities first; no arbitrary build-time I/O or unbounded template evaluation | Enforce step/memory limits; compare diagnostics, cold compile time and cache keys |
| Compiler core | Small syntax -> checked semantic IR -> backend; do not expose a large backend IR as the source language | Check IR independently; keep frontend/check-only cost separate from optimize/link cost |
| Incrementality | Immutable closed interfaces and dependency-tracked queries; bounded inference inside bodies | Public effects/ranges/layout changes invalidate dependents; compare cache on/off hashes |
| Parallelism | Schedule genuinely independent checks; sequential fast path for small edits | Measure wall time, total CPU and aggregate RSS; synthetic scheduler gains are insufficient |
| Backends | Keep the C bridge as an oracle; compare a fast native path and an optimizing path behind the same verified IR | A second backend is accepted only if latency benefits repay maintenance and differential-test cost |
| Link/runtime roots | Capability-based component graph, shared support bodies, whole-program reachability | Byte-attribution reports and matched full applications; linker flags alone are not a language advantage |
| Data model | Closed records/unions with schema-supplied domains; optional columnar/vector views | Canonical codecs and query shape must preserve independent bytes and semantics |
| Tensor/GPU support | Optional typed operations lowered through a narrow buffer/device interface | Device capabilities, layout, aliasing, precision and synchronization stay explicit at boundaries |
| Interop | Generate audited adapters from layout/ownership/capability manifests | A small wrapper does not remove Python, Rust, C++ or GPU runtime bytes from deployment accounting |
| Agent tools | Stable symbol IDs, bounded diagnostics, on-demand API summaries and revision-checked semantic edits | Count schema, retrieval, error and patch tokens as part of the task; never trust edits before rechecking |
| Debug/observability | Optional split metadata and bounded traces with stable source mappings | Smaller release artifacts must remain diagnosable; include needed sidecars in full deployment |
| Packages and portability | Locked capability manifests and optional libraries; target adapters rather than platform promises | Networking, crypto, storage and driver dependencies still count; list unsupported behavior |

The memory alternative deserves a real trial: Perceus describes precise reference counting with reuse in Koka. Its result motivates an experiment for ordinary values; it does not discharge async resource obligations or establish Vive's performance. [Perceus research](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse/).

Similarly, Koka shows that types and effects can be inferred together. Vive still needs its own bounded checker, public effect policy and proof obligations. [Koka effect inference](https://www.microsoft.com/en-us/research/publication/koka-programming-with-row-polymorphic-effect-types/).

Julia's documentation discusses specialization heuristics and the consequences of putting values in types. Use that as evidence to cap specialization and measure code growth, not to eliminate specialization from hot kernels. [Julia performance guidance](https://docs.julialang.org/en/v1/manual/performance-tips/).

MLIR bufferization separates tensor value semantics from buffer storage and in-place analysis. That separation supports the proposed semantic/representation boundary, while its ownership/deallocation steps also show why a high-level tensor expression does not make allocation management disappear. A full MLIR dependency is a compiler-engineering choice to measure, not a mandatory application runtime. [MLIR bufferization](https://mlir.llvm.org/docs/Bufferization/).

Salsa's deterministic query/dependency model is an existing incremental-compilation mechanism to study and possibly reuse; inference must expose correct dependencies rather than hide them in ambient state. [Salsa overview](https://salsa-rs.github.io/salsa/overview.html).

## Agent reliability is a protocol property

Optimize **parse success**, **type/effect/resource success** and **independent-test success** separately. A parseable program can call a nonexistent API, violate ownership, compute the wrong result or corrupt a wire format. No grammar change can guarantee a correct one-shot program for arbitrary tasks.

Compare three production-facing authoring paths over the same semantic core:

- A familiar canonical text surface, used as the transfer-learning control.
- A compact canonical text surface, chosen for actual tokenizer/task measurements rather than fewest characters.
- Revision-checked operations on stable semantic nodes, with a concise text projection. Count node IDs, schema, retrieved declarations and patch metadata; a verbose JSON AST can lose badly to text.

If the model-serving path exposes grammar masks, export a tokenizer-aware grammar for constrained decoding. SynCode and XGrammar provide primary evidence that grammar-guided generation can improve structural reliability and that the decoder's own overhead matters. Their guarantees concern the specified grammar; type, ownership and behavioral correctness still require checks. When a hosted model does not expose token masks, offer compact schema-guided edits and deterministic validation without claiming equivalent guarantees. [SynCode](https://arxiv.org/abs/2403.01632), [XGrammar](https://arxiv.org/abs/2411.15100).

Use one diagnostic envelope: stable code, semantic symbol, span, expected/actual contract, relevant dependency and a bounded candidate repair. Never silently rewrite a program to make it parse. Routine edits must reject stale revisions and recheck the affected dependency slice. The agent asks for only the relevant API contract, rather than rereading a library's implementation or the full specification.

Familiarity has value only when it improves measured agent performance. Human reading comfort has no separate veto over a more reliable compact representation. Conversely, inventing punctuation does not establish a model advantage. Test raw model generation and the constrained/structured path separately so tooling does not get mislabeled as a syntax win.

## Bound the compiler's own work

Use shallow, local constraint solving for normal compilation. Restrict generalization to documented rank-1 rules, canonicalize constraint order, bound diagnostic size and cap optional optimization work per body/module. Store closed interface summaries with ranges, effects, layout obligations and specialization keys. Stop interpreting metadata changes as private edits when downstream semantics depend on them.

Use cheap interval facts, known lengths and dominance checks first. Relational proofs, whole-program analysis, profile-guided specialization and solver work belong in explicit bounded optimization stages. Missing or timed-out optimization evidence preserves the specified operation/check; it must not silently accept an invalid type or select a different numeric meaning. Distinguish an optimizer timeout from failure to establish a required safety contract.

Measure fresh-process check latency, clean build time, private edit, exported domain/effect/layout edit, dependency edit and useful execution separately. A persistent daemon can improve warm work while hiding startup and memory cost. Likewise, optional heavy backend optimization can improve a release while harming the agent's repair loop. Do not add a JIT to every shipped application to solve a compiler latency problem.

The size evidence still points at shared retained code and feature roots. Making integer syntax shorter does not erase generic destruction, sorting, storage, crypto or networking. The existing Defra retained-code report and zero-saving safe-ICF control remain reasons to test descriptor sharing before promising another linker win.

## A falsifiable next implementation plan

| Gate | Deliverable | Measurements and exit |
| --- | --- | --- |
| G0: contracts before syntax | Differential numeric specification: boundaries, intermediate overflow, wrap, conversions, floats and canonical bytes | An independent oracle covers edge cases; proposal, control and implemented subset are labeled separately |
| G1: narrow inferred frontend | Domain-directed locals and private signatures over existing scalar kernels, with explicit exported boundary manifests | Same native/Wasm results; cold check cost, annotations, diagnostic repairs and retained bytes reported |
| G2: authoring pilot | Familiar/compact/structured variants, with identical API summaries and task budgets | First parse/type/test rates, total tokenizer tokens, repair rounds and time to independently passing software |
| G3: compiler budgets | Deterministic checked IR, query dependency tests, inference limits, shared generic code and optional specialization | Cache on/off and worker-count hashes agree; report clean/incremental CPU/RSS and code/dictionary sizes |
| G4: memory and numeric alternatives | Ownership baseline versus reuse-aware RC; bounded/inferred/exact numeric candidates | Include allocator/cycle/runtime costs, useful-work behavior and full deployment bytes; reject hidden mandatory roots |
| G5: application slices | Encoder/CRDT, query/filter, storage transaction, streaming data and one CPU tensor workload | Match Rust/C++/Python/Mojo capability sets where runnable; report unrun targets honestly |
| G6: full Defra gate | Pinned independent integration/FFI, mixed nodes, migrations, recovery and full/lean bundles | Identical accepted behavior and complete deployment accounting before any parity or size-superiority claim |

Reorder the existing backlog so G0-G2 precede a production frontend's syntax/type freeze. Do not build a second complete language before discovering whether agents actually benefit. Keep all 91 finding dispositions and 24 requirement IDs; the point is a coherent combination with explicit residual costs, not a union of every language's features.

The [gate-to-requirement ledger](data/first-principles-gates.json) maps this revision to every existing requirement and finding. It records review obligations, not newly achieved safety or performance claims. Existing finding-specific costs and conflicts remain in the [full disposition matrix](design-coverage.md).

### Agent pilot protocol

Use a development set to design notation and a separate held-out set to evaluate it. Cover arithmetic/bounds, parsing/codec, containers, API integration, resource errors, small async tasks and changes to unfamiliar modules. Fix model versions, serving/tokenizer configuration, tools, API information, random seeds where supported and time/attempt budgets. Sample more than one model family. Log training-set contamination risks and model familiarity.

Count teaching material, retrieved interface/schema, all prompts, output, diagnostics, tool envelopes, patches and repair rounds. Report tokenizer counts by named encoding; character counts or language lexer tokens are not substitutes. Report hidden/billed reasoning usage only when observable. Include decoder-mask overhead and structured-edit metadata in latency and token accounting.

Use paired tasks and bootstrap intervals. Predeclare the smallest worthwhile improvement and non-inferiority margins before the held-out run. The existing 80% whole-task token goal remains a research hurdle, not a result. Reject a shorter surface if test success drops, repair latency rises, or the effect disappears after teaching/tool costs. Keep raw samples and failures, rather than only a winning mean.

### Semantic and footprint regression corpus

Include negative values, 0/1, every chosen storage boundary, signed minimum division, division/remainder signs, wide intermediates, narrowing, shifts, explicit wrapping, exact-integer promotion, NaNs, signed zero and serialization roundtrips. Exercise unconstrained examples and accumulators so inferred defaults do not make the smallest programs painful. Public range/effect changes must invalidate cached callers. Foreign inputs are validated before entering safe domains.

For size controls, use the same exported roots, safety behavior, linker and unwind policy. Attribute code, data, dictionaries, alignment, debug metadata and external runtime separately. A narrower field can save no file bytes, worsen padding, or retain conversion code; only a complete measured artifact settles that question. Benchmark steady-state kernels and useful workloads, then startup and peak/aggregate memory.

## What is decided and what remains open

Decided: agent task success and total cost lead; no mandatory width-oriented source model; semantics and representation are separate; cross-profile correctness is invariant; local inference and stable boundary contracts are preferred; source/IR/tool costs all count; runtime components remain optional; deployment claims require full feature parity.

Recommended next experiment: range/domain-directed numeric inference with a bounded compiler budget. Still open pending evidence: fallback for underconstrained programs, the winning text/structured authoring form, ordinary sharing/RC policy, backend split, precision defaults and the measured specialization budget. Cosmetic type renaming is not the experiment.

Implemented now: the prior arithmetic subset, research and design review, the independent interval/layout probe, and updated requirements/roadmap. No production inference engine, universal agent-success guarantee, GPU compiler or full Defra rewrite has been created by this revision.
