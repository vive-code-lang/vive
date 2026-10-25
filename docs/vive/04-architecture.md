# Architecture alternatives and decisions

Status: recommended research architecture, revision 0.1. Decisions are provisional and reversible until validated. The completed catalogues are the input; a proposal is never labeled achieved.

The [revision 0.2 first-principles review](17-first-principles.md) reopens all architectural assumptions, including numeric domains, syntax, inference, memory sharing, compiler budgets and agent edit protocols. B remains a candidate over a verified static core; its C/Rust-like surface and fixed-width defaults are controls, not final constraints. Human source readability is not a primary objective. Agent success and complete task/deployment costs determine the winner against A and C.

## Three coherent alternatives

| Dimension | A: Familiar surface over restricted Rust | B: Static native core with checked obligations | C: Managed typed bytecode/Wasm-first |
| --- | --- | --- | --- |
| Source | Rust subset or canonical readable projection | C/Rust-like ASCII functions and braces | Expression-oriented typed records/functions |
| Types | Rust nominal types, traits, ownership | Nominal types, local inference, rank-1 generics | Static records/unions with local inference |
| Memory | Rust ownership, borrowing, optional arenas | Unique ownership, lexical borrowing, arena library; explicit shared owners | Tracing GC or reference-counted VM objects |
| External resources | Checked wrapper/lint plus explicit async scopes | Separate must-finalize obligations and consuming typestates | Linear resource handles outside managed heap |
| Errors/effects | Result plus annotations/tool summaries | Result and finite declared effect sets | Result with VM-controlled async effects |
| Concurrency | Tokio/scoped Rust libraries | Opt-in bounded structured task runtime | VM tasks, isolated heaps, bounded mailboxes |
| Generics | Rust monomorphization and explicit trait objects | Shared dictionary bodies first; measured specialization | Shared bytecode plus optional JIT specialization |
| Modules | Rust crates; restricted exported inference | Explicit interfaces; independent body queries | Serialized module signatures and bytecode validation |
| Macros/reflection | Restrict macros; reuse derives | Compiler-owned derives only initially; opt-in metadata | Runtime introspection with metadata budget |
| Backends | rustc native/Wasm | Checked IR -> LLVM candidate; early C bridge | Bytecode/Wasm, host VM; native AOT optional |
| FFI | Existing Rust plus C wrappers | C ABI to Rust/C libraries; no stable Rust ABI promise | Host functions, WIT, C adapter |
| Main strength | Fastest route to Defra libraries and familiar tooling | Can express stricter semantics and optional runtime | Simple uniform execution and instrumentation |
| Main weakness | Limited semantic novelty; Rust complexity remains | New checker, runtime, wrappers, ecosystem and soundness risk | VM/collector footprint and host limitations |

All three use immutable bindings by default, explicit options, checked arithmetic, declared public APIs, canonical formatting, versioned packages, and behavior tests. A supplies these partly by restrictions and tooling; B builds them into semantics; C verifies bytecode plus source. None requires natural-language executable syntax, self-hosting, a custom IDE, GPU support, or a registry.

## Memory strategy comparison

| Strategy | Memory behavior | External resources | Concurrency/FFI | Decision |
| --- | --- | --- | --- | --- |
| Ownership/borrowing | No mandatory collector; restrictions on aliasing | Affine use alone permits abandonment | Transfer/share rules and audited wrappers needed | B default candidate |
| Tracing GC | Cycles collected; pause/throughput policy needed | Finalization too late and unreliable for protocol completion | Heap runtime and foreign roots required | C; optional package research for B |
| Reference counting | Deterministic decrement; cycles and count traffic | Can run synchronous cleanup, not prove async completion | Atomic counts/weak edges may be needed | Explicit shared owner library |
| Arenas/regions | Cheap grouped reclamation; possible excess retention | Need separate release obligations | Region escape checks and task lifetimes | Library for parsing/transactions |
| Manual allocation | Maximum control; unsafe obligations | Explicit but unenforced release by default | Audited low-level boundary | Unsafe runtime implementation only |

Avoid an invisible hybrid where the same value's lifetime changes with optimization mode. A type must declare when it is shared, region-bound, or uniquely owned. Arena reset cannot discharge a protocol obligation.

## Evaluation and selection

Hard constraints come before scoring: equivalent independent correctness, no weakened safe semantics, complete footprint accounting, and explicit resource/target limits. Conditional planning weights: correctness/safety 35%, full-task agent cost 25%, deployment size/reach 20%, useful-feedback latency 10%, library/bootstrap cost 10%. These are project priorities, not numerical experimental scores. Do not convert 91 dispositions into a feature-count victory.

**Recommend B as the research specification, with A as its mandatory competing implementation experiment.** A is the lower-risk route to a usable Defra kernel. B is worth continuing only if its obligation system or editing model creates a measurable benefit that A cannot reproduce economically. C is retained as an option for hosted automation and rejected as the default for the first small native database kernel because its runtime cost conflicts with the deployment goal.

## Decision records

### ADR-001: local checking and declared interfaces

Choose explicit exported parameter/return types, effects and resource contracts. Infer private locals bidirectionally. Reject unrestricted global inference for the initial design. Evidence: PRO-017/018/024 and CON-015/018. Cost: public annotations. Reversal: allow bounded inference summaries later if invalidation remains explicit. Validate with private/public edit graphs and deterministic diagnostics.

### ADR-002: ordinary ownership plus checked resource scopes

Use affine ordinary values and distinct must-finalize resource obligations. `using` registers a bounded cleanup contract; consuming transitions transfer the obligation. Reject treating Drop/GC/arena reclamation as a proof of protocol completion. Evidence: PRO-006/029/034/044, CON-005/020. Residual cost: more complex CFG and async lowering. Reversal: keep the same API as a lint/restricted-Rust projection if static rules are too costly. No soundness proof is claimed.

### ADR-003: strict, explicit semantics

Strict left-to-right evaluation, explicit casts, exhaustive unions, no null, no ambient I/O, no silent repair. Checked overflow and bounds behavior must match across profiles. Evidence: PRO-003/012/027/035/039, CON-006/017/024/032. Cost: annotations and occasional boilerplate. Reversal: syntax can evolve by editions; safety rules cannot silently vary by optimizer setting.

### ADR-004: backend-independent IR, one production backend first

Use a small checked IR with source spans, effect summaries, ownership operations and explicit cleanup edges before SSA. Rust is the implementation-language recommendation for compiler safety and library reuse; no production compiler is built in this research phase. A C bridge tests basic AOT feasibility without committing to C as the production backend. LLVM is the first production candidate. Cranelift/MLIR remain deferred. Evidence: PRO-032/037, CON-023/037. Cost: backend dependencies and debug/source mapping. Reversal: keep IR versioned and backend-neutral.

### ADR-005: size through optionality and attribution

No mandatory scheduler, GC, reflection table, regex engine, network stack or Wasm interpreter for a pure kernel. Reachability, section collection and generic-sharing policy are implementation choices to measure. Full Defra features still bring their real dependencies. Evidence: PRO-001/014/040, CON-014/019/031/041. Reversal: permit optional runtime packages with declared capability/footprint effects.

### ADR-006: familiar source and machine-readable tooling

Choose familiar textual constructs as the candidate, with validated symbol edits, compact JSON diagnostics, and canonical formatting. Source text remains authoritative. No assumption is made that fewer punctuation marks or a novel grammar reduces billed tokens. Evidence: PRO-043/047, CON-025/026/044. Reversal: compare source projections experimentally before standardizing syntax.

### ADR-007: explicit host profiles

Specify bare browser Wasm, WASI 0.2, WASI 0.3 and native adapters independently. No capability is silently emulated or removed. Evidence: PRO-013/019/031/032, CON-016/039. Cost: multiple adapters and CI runners. Reversal: narrow supported targets according to measured value; retain the portable core.

### ADR-008: share bodies, prove redundant checks, budget specialization

Provisionally share representation-compatible generic bodies and retain a common fallback. Validate layout/range facts before removing unreachable failure checks; unknown, timed-out or invalidated facts retain the check. Signed arithmetic and all observable error outcomes remain fixed across profiles. Specialize selected hot layouts only when measured speed benefits justify retained bytes, dictionaries and build cost. Use a bounded backend search for release size, while keeping edit-time checking independent. Evidence: PRO-040, CON-037; REQ-014/021/023. The [follow-up](14-size-optimization.md) measures a 64-layout shared/hybrid/specialized family, including equally proven Rust controls and 192 index lemmas. Costs: dynamic dispatch, dictionaries, proof validation and profile dependence. Reversal: use explicit library sharing in restricted Rust if a production generic/proof compiler is not justified. The arithmetic frontend implements release search; automatic generic lowering, proof caching and byte-budget selection remain proposed.

The [pinned application inventory](15-defra-baselines.md) strengthens the reason to test this policy on real code: 852 repeated generic families hold 10.3 MB of unique executable bytes, including ordinary drop glue and stable sorting. Conservative linker folding yields zero savings. These are family totals, not predicted removable bytes. Descriptor sharing must preserve layout, initialized-state flags, destruction order, comparator behavior and unwinding, with dictionary costs measured. Async/fallible resource obligations remain distinct from ordinary drop glue.

## Feature placement and bloat budget

| Layer | Included responsibility | Budget/control |
| --- | --- | --- |
| Core language | Scalars, records/unions, functions, control, ownership, effects, scopes, modules | Versioned grammar and rule count; no one-feature-per-language union |
| Standard library | Option/Result, spans, iterators, allocator interfaces, bounded tasks/channels | Imported independently; no implicit link-all behavior |
| Optional packages | SSH, database/storage, crypto, JSON/CBOR, networking, arrays, actors, proofs | Feature manifest and retained-symbol report |
| Compiler | Parsing, type/resource checks, IR verification, deterministic queries, debug maps | Separate timing and memory for every phase |
| Agent tools | API summaries, revision-checked edits, targeted tests, diagnostics | Count input/output context and schema tokens |
| Documentation/UI | Searchable spec, evidence labels, examples, trace views | Static local site; no hosted dependency |

Record grammar surface, compiler modules/LOC/dependencies, runtime bytes, complete artifacts, documentation tokens, and agent context separately. A small binary purchased with huge teaching context or an unmaintainable checker is not a complete win.
