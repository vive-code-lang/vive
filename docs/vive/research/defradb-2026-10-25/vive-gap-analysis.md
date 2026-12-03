# Vive readiness and language-design requirements for DefraDB

Source audit, 2026-10-25. This memo is part of the 30-minute DefraDB/Vive study. It reads the implementation rather than treating the proposed language grammar as shipped functionality. No compiler build, benchmark, or new execution was performed.

## Recommendation

Use DefraDB to select the next coherent slice of Vive: **typed records and sums, borrowed slices, explicit foreign layouts, and a callable checked function over host-owned data**. The first useful workload is synchronous index-choice/order-compatibility logic. Keep Rust responsible for parsing, storage probes, query execution, transactions, authorization and scheduling initially. This exercises genuine application data without first requiring an async runtime, a tracing collector, a stable Rust ABI, or the complete GraphQL frontend.

The current repository has two real but separate implementation tracks. The Python frontend has useful numeric-domain inference and C/Wasm output. The Lean core has much deeper resource, control-flow and concurrency models, an executable checker, and selected native lowering. Neither alone presently exposes a practical typed Rust-callable planner component. Their connection, rather than additional isolated proof examples or more grammar, is the critical path.

Evidence identifiers below resolve to exact source ranges in the source index. Vive is pinned locally at `24c01c056e8c6a5c406d775234351200fd46a930`; Rust DefraDB at `76e33a06a85d4e5108a59f2aac92070df70e51de`. The Vive checkout began sparse; `experiments/` files were first inspected with `git show HEAD:path` and are now materialized for local source navigation.

## What is actually implemented

| Area | Observed implementation | What a database port still needs |
| --- | --- | --- |
| Numeric source frontend | The parser recognizes functions, domain declarations, `i64`, `bool`, expressions, bindings, calls, `if`, `while`, and returns. Domain bounds fit the signed 64-bit transport. The checker delegates domain programs to monomorphic inference. [V1] | Bytes, strings, records, sums, slices, user data layouts, complete numeric families, recoverable application errors. |
| Domain inference | A finite union-find-style constraint implementation resolves monomorphic locals/private signatures and lowers domain checks into guard functions. [V2] | Domain contracts connected to a typed IR; representation inference; compositional modules; no implicit promise that narrow domains already produce narrow fields. |
| Numeric native ABI | Every function uses scalar `bl_i64` or `bl_bool`; exports are `bl_fn_*`. Native builds use shared PIC C output; Wasm builds are `wasm32`, no standard library, no entry point. [V3] | C-compatible aggregates/spans, opaque owners, error returns, imports/callbacks, layout manifests and testable release ownership. |
| System core values | Runtime values are a `UInt64`, vacant slot, or owned `Array UInt64`; types are `vacant`, `word`, `owner`. [V4] | Typed application fields and heterogeneous storage, byte-oriented interfaces, recursive plan data, richer outputs. |
| System core control | Finite procedure tables with primitive operations, branches, calls, tail calls, and structured forks. Loops/recursion are modeled and checked. [V5] | Usable product/sum values and operations in the same executable pipeline, rather than manual word-array encodings for every application type. |
| Products/sums/generics | `Types.lean` proves ownership preservation and erased-expression identity for a separate value-moving calculus with words, handles, opaque parameters, pairs and sums. [V6] | Integrate this value calculus with the executable System frontend, memory representation and C lowering. A theorem over its expression tree does not instantiate a generic ABI. |
| Views and aliasing | A formal span/loan model represents allocation identity, offsets, lengths and disjointness; the System core has a scoped-view primitive. [V7] | An ordinary source slice API; foreign-pointer provenance and retention rules; safely shared immutable backing for query/schema data. |
| Native System backend | The emitter produces C procedures and a standalone `main`; entry slots must start vacant and both exits must discharge owners. Only the `system` dialect has this ordinary lowering. [V8] | Library entry points accepting host inputs, returning values/owners, calling host APIs, and a clear trusted wrapper. |
| Runtime scheduling | The generic semantics allows waiting and adversarial scheduler choices. The native System probe uses one `pthread_create` at a fork, joins it, and falls back to running the sibling synchronously if creation fails. [V5, V9] | A reusable execution interface compatible with the database's existing executor, worker budget, thread-affinity and cancellation model. The probe is not a production pool. |
| Resource protocols | Selected modeled libraries cover queues, publication, allocation custody, transaction settlement, socket behavior and cancellation recovery. Library-law composition is proved. [V10] | Concrete DefraDB adapters, their raw semantics, and proof/test evidence tying actual foreign behavior to each law. |
| Effects | The numeric source grammar has no effects syntax. The core models effects through library-specific primitive rules and global-state laws, not a shipped general `!{alloc, io, spawn}` inference system. [V1, V5] | Closed capability summaries for ordinary library and foreign calls, connected to source checking and IR. |
| Production integration | Current docs explicitly call the numeric ABI internal, the two tracks unconnected, and full DefraDB integration unrun. [V11] | One end-to-end Rust process invoking an actual Vive component on real database data, with independent correctness and ownership checks. |

The important interpretation is not that Vive lacks expressiveness: the core can encode general computation. It lacks the **application-facing composition** that makes these mechanisms practical and auditable in the same compiled program. Hand-encoding a schema, filter tree and ownership state into untyped `UInt64` slots could demonstrate computability while teaching little about the intended language.

## Semantic inconsistencies to resolve before joining the tracks

### Checked domains and machine-word arithmetic are different contracts

The numeric frontend's `+`, `-`, `*`, division and remainder check signed overflow/invalid division and trap. Its `wrapping_add` is explicitly different. The System core's word is `UInt64`; its add/subtract/multiply are ordinary `UInt64` operations and the C backend prints direct arithmetic on unsigned words. These two meanings are both legitimate, but cannot be merged merely by renaming their numeric types. [V3, V4]

For DefraDB, introduce explicit semantic families at the checked IR boundary: machine bits/modular counters, bounded counts/indices, signed database integers, floating values and encoded bytes. Map each source domain to one family and one operation policy. Do not let backend choice, an inferred storage width, or a cast from Rust's `u64` silently change arithmetic. Query limits and offsets already use `u64`, so signed-64 transport alone does not cover the foreign contract. [D1]

Compiler checks must distinguish two cases. A compiler proof failing to establish an optimization preserves the existing check. A user query that exceeds a configured budget returns an application error through a declared result; it should not inherit a process-killing arithmetic trap. This preserves the current control experiments while making embedding usable.

### Ownership conservation is necessary but not sufficient for a borrowed planner input

The allocation theorem counts owners and receipts created within its modeled banks. A Rust-owned schema/filter slice is not automatically one of those banks. A foreign adapter must establish the backing identity, accessible range, alignment, initialization and time during which Rust cannot invalidate it. The span model gives the needed vocabulary; the adapter remains the place where facts about raw pointers enter. [V4, V7]

The immediate design should use a call-scoped immutable borrow for input and either caller-owned output storage or one explicit owned result. Returning a plan that holds a pointer into the caller's temporary filter requires the plan's type/lifetime to retain that dependency; otherwise the implementation should copy selected stable IDs or allocate in a plan-owned arena. C layout compatibility alone does not establish this lifetime rule.

### The callable boundary must be designed, not inferred from `main`

`Native.emit` has a correct executable-entry story for its controlled environment: create vacant rows, invoke the selected procedure, report results. `checkExecutable` explicitly rejects owned input and output at the CLI boundary. Those rules are appropriate for a standalone experiment but are not the intended interface of `plan(query, schema) -> plan`. [V8]

Add a checked library-entry form with a closed type, effects, input ownership and result ownership. The entry wrapper should establish the starting representation, invoke the same checked body, and translate both declared exits. Keep the proof of a closed executable and the proof of an externally callable library function separate; neither should become a pile of exceptions for the other.

## Why index selection is the right first workload

The Rust planner provides an unusually clean split. `select_best_index_with_estimates` is synchronous and returns a reference to one input index. Its selection rule prefers the smallest count only when **all usable indexes** have estimates; otherwise it uses the shape score. Ties retain their observable input-order behavior. `can_be_ordered_by_index` and `can_be_ordered_by_filtered_index` test field-prefix ordering and whether every direction agrees or every direction is reversed. These are useful production decisions and require typed collections, optional values and explicit borrowed outputs. [D2]

The estimation path is different: it calls a foreign `DocFetcher`, probes indexes asynchronously, applies bounded counts, and deliberately skips estimates for cursor pages because a cursor's seek key belongs to its original index. Porting that code first would force a new async/foreign-future interface before establishing a simple callable data boundary. Keep the probes in Rust and pass their completed observations into Vive. [D3]

The extraction should not serialize the entire AST through JSON just to cross the language boundary. Rust can lower its validated structures into immutable borrowed tables: interned field identifiers, index descriptors, normalized operator/value tags, order terms, optional counts and input-order identities. Vive returns an index ordinal plus direction and supported-prefix information. Rust retains ownership of the original structures and converts the selected ordinal back into its current types. This is a proposal, not an implemented ABI.

The first interface does not require a general-purpose hash map: estimates can arrive as a parallel table keyed by the stable index ordinal. It does not require a generic closure ABI: the scoring predicate is code inside the component. It does not require a collector: the inputs are borrowed and the output is compact. It does require language-level typed records and sums, checked slices and machine representations, because these are the building blocks we want to validate rather than hide inside handwritten wrappers.

Once the decision kernel works, extend it to filter-to-scan translation. Preserve the existing distinctions between exact/prefix/range/IN/OR scans, inclusive bounds, residual filtering and cursor identity. [D1] A more ambitious next step is a typed arena of plan nodes whose children are indices into the arena. That representation supports recursive structure without first selecting a global GC strategy and makes a single plan owner sufficient for cleanup.

## Required language mechanisms, and what belongs in libraries

### Put in the checked language/IR now

1. **Nominal records, closed sums and exhaustive matching.** They represent index descriptors, operator classes, `Option`, `Result`, scan variants and typed plan nodes. The existing value-calculus work is directly relevant, but must lower through the same executable pipeline. New syntax is secondary to that connection.
2. **Read-only and mutable spans tied to an owner.** Include element type, length, backing identity and access mode. An owner cannot move or free while an outstanding borrow can be used. The first foreign call needs lexical borrows, not arbitrary lifetime inference or shared mutable graphs.
3. **Closed callable interfaces.** Represent argument/result layout, effects, allocation ownership, thread transfer and failure. Generate a C wrapper and a Rust declaration from this one description. C ABI is the stable rendezvous; direct reuse of Rust enums, trait objects, `Vec`, `String` or `Future` layouts is not required.
4. **Separate recoverable results from traps.** A malformed/unsupported plan, exhausted configured budget, and absent estimate are different outcomes. Preserve owners on all returned alternatives. Arithmetic traps retain their specified meaning, but expected query failures must be expressible without killing the host process.
5. **Explicit numeric semantics and conversions.** Keep semantic range distinct from representation and optimizer facts. Transport signed, unsigned and byte quantities deliberately. Bounds conversions into pointer-sized lengths happen at the boundary, after checking representability.
6. **A checked typed IR used by both frontends/backends.** Incorporate the resource/ownership facts already modeled; retain a small independently checkable form. Do not add record-special-case C emission to one frontend and unrelated ownership-special-case emission to the other indefinitely.

### Keep as standard/host libraries initially

- JSON/GraphQL parsers, string interning, Unicode case conversion, canonical codecs, ordering/comparison policies, allocation arenas and collection algorithms.
- DefraDB query operators and rewrites, index cost rules, cursor encodings, schema version identities, authorization and storage snapshots.
- Scheduling, event loops, bounded queues and foreign-future adaptation. Language signatures describe the effects/ownership; a library supplies the mechanism.
- CRDT merge policies, conflict handling, transaction retries and networking. The language should make their lifecycle obligations expressible, not bake DefraDB-specific behavior into syntax.

The language needs enough expressive power to implement these libraries cleanly. It does not need every library to be native Vive before the planner experiment is valuable.

### Defer until a workload requires them

General higher-rank lifetime inference, polymorphic recursion, a mandatory effect-handler runtime, tracing GC, arbitrary structural reflection, a stable ABI for all internal types, async traits across FFI, distributed exactly-once syntax, and a new work-stealing scheduler are not prerequisites for this first component. DefraDB does not justify adding them by itself.

## A staged implementation plan with acceptance evidence

| Stage | Deliverable | Real acceptance evidence |
| --- | --- | --- |
| A: unify contracts | Typed IR records/sums/spans and explicit numeric policies; callable function signature; ordinary C lowering | The same small typed function accepts Rust-owned inputs and returns a result through one generated interface; malformed boundary representations and ownership violations are rejected or return declared errors. |
| B: useful pure port | Order-compatibility and index-choice functions on normalized input tables | Differential corpus from pinned Rust helpers, including zero indexes, nonmatching indexes, equality-fixed prefix, mixed directions, equal scores, partial estimates and count ties; compare selected original index identity and direction. |
| C: planner fragment | Filter-to-scan rules and typed arena plan output | Query result/error equivalence in the existing Rust executor; inclusive/exclusive ranges, null/missing fields, nested JSON and residual-filter behavior. Reuse independently maintained fixtures. |
| D: pull execution adapter | One selected stream operator with host cursor input and borrowed current row | Early limit, end-of-stream, source error, caller cancellation and close error preserve row lifetime and release obligations; compare actual observable rows and ordering. |
| E: scheduler policy experiment | A bounded admission/ready-order decision component driven by the existing Rust executor | Admission, fairness policy and cancellation tests under replayed event schedules; no stranded permits/owners; matched-load measurements. The Rust runtime remains the executor. |
| F: broader language readiness | More planner nodes, canonical values/CRDT and transaction adapters | Mixed-language full-process integration, explicit supported feature matrix, retained dependency attribution and end-to-end performance. A kernel success does not satisfy this stage. |

Each stage should leave a usable component, not merely a new toy program. A scalar scoring helper alone is too weak if it simply shifts the actual algorithm and data normalization into the Rust wrapper. The wrapper should handle representation and borrow establishment; the selected algorithm should genuinely live in Vive.

The proposed first port is **not** a shortcut to claim a smaller database. A process retaining Rust's planner, executor and all dependencies may grow due to adapter code. Measure the marginal component cost, wrapper cost and total binary separately. Only later removal of the old path can establish net deployment savings.

## The next executor port needs a lifetime protocol

`PlanNode` documents `init -> start -> next* -> close`. It is mutable and single-task owned; it explicitly does not require `Sync`. `value()` borrows the current document after a successful `next`. The native and Wasm async trait forms differ in their Send requirement. [D4] That is direct evidence for a language interface that distinguishes **can be moved to another thread**, **can be shared concurrently**, and **is currently borrowed**.

Do not model every plan as shareable just because the host currently wraps parts in `Arc`. Do not model a `RowView` as valid forever just because its bytes have not yet been freed. It is invalidated when the cursor advances or closes. A useful source contract is a cursor owner with `next(&mut cursor)` returning a row loan tied to the cursor's current state, or an explicitly owned row. Returning that loan prevents another mutation of the cursor while the consumer still uses it.

`LimitNode` presently deep-clones each accepted source document into its own `current_doc`. [D5] A zero-copy Vive alternative is a real optimization experiment, but changing the ownership behavior changes what callers may retain. First state the allowed lifetime; then benchmark copies removed. A bare borrowed pointer without that contract is not a faster equivalent.

Authorization also makes order part of correctness. `PermissionFilterNode` holds an ordered future queue with a maximum of 16 checks, retaining source order while overlapping remote work. [D6] A generic unordered task collector would change output and therefore `LIMIT`/cursor behavior. The useful abstraction is a bounded **ordered** asynchronous map whose queued jobs own their inputs and whose cancellation disposition is explicit. It is a library combinator, not necessarily a core-language feature.

## Formal claims that survive, and claims that require new work

The strongest current result is conditional and compositional: an accepted program preserves the represented invariants for every finite modeled schedule **when the primitive implementations satisfy the library laws**. `Language.Laws` explicitly requires preservation under effects, safe partitioning and recombination, and stability under sibling actions. [V5] This gives a good place to attach the Defra adapter's obligations.

It does not automatically prove:

- that C emission or Clang preserves those semantics;
- that a Rust allocation supplied by a raw pointer has the declared identity/range/lifetime;
- that two independently modeled libraries do not secretly alias the same foreign state;
- that a dropped foreign future has finished a write or released a database snapshot;
- that cancellation returns promptly or a remote authority eventually answers;
- that the planner chooses an equivalent query plan, preserves errors and authorization, or emits canonical bytes;
- that the whole database is deadlock-free or transactionally correct.

The source already documents these boundaries rather than hiding them. `System.unwind` says its library has no pending foreign operations. The task-protocol model retains a reaper when an external response is absent. The device-grant model separates a cancellation acknowledgement from target completion and preserves the write grant until the latter. [V10] Use those distinctions in the real adapter instead of reading “resource-safe” as “drop handles and everything is settled.”

There is a subtle composition condition. `Link.laws` proves composition for two families with separate state and framed effects. [V12] A Rust storage handle and a Vive buffer might reference the same memory; merely placing them in two family components does not make them independent. Either give them one shared model that exposes the aliasing or enforce non-aliasing at the boundary. The proof does not establish that arbitrary foreign libraries commute.

For the pure planner component, the new proof obligation can be deliberately small: normalized input tables are well-formed and stable for the call; every selected ordinal is in range; the output describes an admissible input index; all temporary owners are released; the C wrapper preserves the representation. Full optimizer equivalence is a separate behavioral theorem/test corpus, not a corollary of ownership.

## Source index

All `V` references link to the inspected Vive source at `24c01c056e8c6a5c406d775234351200fd46a930`. All `D` references use Rust DefraDB pin `76e33a06a85d4e5108a59f2aac92070df70e51de`.

- **V1:** [numeric parser and checker](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/experiments/compiler.py#L21-L25) (lines 21–25), [type parser and domains](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/experiments/compiler.py#L75-L122) (lines 75–122), [domain delegation](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/experiments/compiler.py#L199-L239) (lines 199–239).
- **V2:** [domain inference and guards](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/experiments/domain_frontend.py#L128-L178) (lines 128–178); [declared scope and internal ABI](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/18-domain-frontend.md?plain=1#L43-L63) (lines 43–63).
- **V3:** [arithmetic C semantics](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/experiments/compiler.py#L292-L317) (lines 292–317), [scalar signatures](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/experiments/compiler.py#L366-L375) (lines 366–375), [native/Wasm build policy](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/experiments/compiler.py#L401-L432) (lines 401–432).
- **V4:** [System values](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/SystemBank.lean#L9-L26) (lines 9–26), [types and arithmetic](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/SystemOps.lean#L6-L39) (lines 6–39), [primitive set](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/SystemOps.lean#L52-L89) (lines 52–89), [custody and unwind theorem](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/System.lean#L102-L145) (lines 102–145).
- **V5:** [control language and library laws](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Language.lean#L12-L72) (lines 12–72), [modeled waiting and scheduling](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Language.lean#L126-L171) (lines 126–171).
- **V6:** [separate generic value calculus](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Types.lean#L13-L99) (lines 13–99), [ownership theorem](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Types.lean#L138-L168) (lines 138–168), [instantiation and erased code](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Types.lean#L224-L247) (lines 224–247).
- **V7:** [spans and subspans](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Memory.lean#L13-L105) (lines 13–105), [physical placement premises](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Memory.lean#L109-L161) (lines 109–161).
- **V8:** [ordinary native emitter and scope](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Native.lean#L81-L125) (lines 81–125), [closed executable admission](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Frontend.lean#L387-L408) (lines 387–408), [exact source image guarantee](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Executable.lean#L11-L31) (lines 11–31).
- **V9:** [native fixture allocation and runtime fork](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/bench/native/runtime.c#L65-L121) (lines 65–121), [runtime row representation](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/bench/native/runtime.h#L10-L36) (lines 10–36).
- **V10:** [documented proof boundaries](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/DESIGN.md?plain=1#L101-L113) (lines 101–113), [pending recovery ownership](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/TaskProtocol.lean#L5-L50) (lines 5–50), [cancellation and device grants](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/DeviceGrants.lean#L50-L74) (lines 50–74).
- **V11:** [repository capability statement](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/AGENTS.md?plain=1#L3-L9) (lines 3–9), [domain frontend scope](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/18-domain-frontend.md?plain=1#L1-L3) (lines 1–3).
- **V12:** [independent-library state and laws](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/Vive/Link.lean#L29-L81) (lines 29–81).
- **D1:** [scan parameters and variants](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/types.rs#L11-L61), [scan alternatives](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/types.rs#L118-L175).
- **D2:** [order compatibility](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L227-L331), [choice and scoring](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L334-L443).
- **D3:** [asynchronous bounded estimates](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L19-L95), [cursor-specific selection identity](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L98-L139).
- **D4:** [plan lifetime, borrows, Send and close](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/traits.rs#L16-L56).
- **D5:** [limit's next/value/close and owned copy](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/limit.rs#L70-L106).
- **D6:** [bounded ordered authorization futures](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/permission_filter.rs#L22-L76).
