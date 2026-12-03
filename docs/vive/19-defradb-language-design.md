# DefraDB as a design workload for Vive

The October 25, 2026 study compared the Go and Rust databases, the Rust storage engine and Vive at the [recorded revisions](research/defradb-2026-10-25/source-manifest.json). It used source inspection and upstream test results to propose an index planner as the first port. The [study notes](research/defradb-2026-10-25/README.md) explain the choice. The [port guide](https://github.com/vive-code-lang/defradb) shows how to run the resulting integrations.

## Recommendation

Use DefraDB to develop **an interoperable systems language with explicit data, ownership, failure, and execution contracts**. Start with its index planner and the policy that schedules index-estimation probes. Keep the existing Rust parser, storage engine, transaction machinery, executor, networking and operating-system adapters around the new component.

The next language milestone should connect Vive's numeric frontend and checked systems core into one callable implementation supporting records, tagged alternatives, borrowed typed slices, and recoverable results. Another scalar benchmark, a new surface syntax, or a replacement thread scheduler would miss the main integration problem.

The two databases do not imply that Vive needs database-specific syntax. They provide unusually good tests of general mechanisms: dynamic schemas, recursive data, ordered iteration, resource-bearing callbacks, retryable effects, canonical encodings and optional runtime components. A successful first port should perform real planning decisions while retaining a small, reviewable foreign boundary.

These are requirements Vive must express, not capabilities Rust lacks. Rust can implement arenas, protocol wrappers, shared generic bodies and the same planner decomposition. The case for a new language depends on better complete-task cost, defaults and composition under equivalent behavior; this source audit alone does not establish that advantage.

### The main conclusions

1. **Planning, probe scheduling and runtime scheduling are different components.** Both databases execute stateful pull plans. Rust separately places requests on a worker pool. Its index estimator is a useful intermediate state machine that can move without moving asynchronous I/O.
2. **The main missing Vive feature is composition.** Useful numeric and ownership work exists, but not yet one typed Rust-callable planner module with the required data and error interface.
3. **Memory safety is only one correctness layer.** A live cursor may prevent commit; a dropped commit handle may leave a commit running; a transaction may validate only fields explicitly declared as dependencies. These obligations cannot be reduced to freeing memory.
4. **Optimization must preserve exact operation semantics.** Missing versus null, migration order, residual filters, ordering, floating-point evaluation, and errors all constrain legal transformations.
5. **Interop is part of the language design.** Layout alone is insufficient: ownership, borrow duration, callback thread, blocking permission, panic containment and allocator identity matter.
6. **Smaller deployments require control of retained components.** Runtime and generic-code sharing are promising, but replacing a small planner inside the same Rust host will initially retain almost all of the database.

## 1. What was examined

| Evidence role | Pinned source | Meaning |
| --- | --- | --- |
| Go default-branch source | `a19570c8200a4e4d98fb572183157e828379cb98` | Current `develop` at retrieval. |
| Rust default-branch source | `76e33a06a85d4e5108a59f2aac92070df70e51de` | Current `main` at retrieval. |
| Rust's Go runtime oracle | `53f0e76a32d1761e3396a88ce607ebc3e37baa5a` | The runtime against which its compatibility workflow tests. |
| Rust's Go FFI client/corpus | `c4b4e2c623b8c25e22f7972370bf2ffdcdfd30d1` | A separately pinned client and test corpus. |
| Regolith used by current Rust | `3c3607082c96c84c33a4afef0c7ceb981edfaf54` | The patched storage-engine dependency used by the main database path. |
| Vive implementation | `24c01c056e8c6a5c406d775234351200fd46a930` | Local checkout examined; not claimed to be a freshly fetched remote tip. |

The Rust compatibility constants are more authoritative than the README's release shorthand. Current Go is 68 commits ahead of the selected runtime oracle. That is a reason to maintain a separate forward-compatibility lane, not evidence that Rust lacks every intervening fix. Earlier Vive application measurements use Rust `53981f6b4b1b73bdcb5acfa793e49c1aeca01b14`, so they cannot be relabeled as measurements of this study's Rust source. [Compatibility constants](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-version/src/lib.rs#L3-L26), [Go drift](https://github.com/sourcenetwork/defradb/compare/53f0e76a32d1761e3396a88ce607ebc3e37baa5a...a19570c8200a4e4d98fb572183157e828379cb98).

The [capability inventory](research/defradb-2026-10-25/capability-inventory.md) compares both implementations across ten product areas. Their common module names are not a parity result. Rust has a broader vector/search implementation, its storage engine differs, and its release bundles expose different target capabilities. Select the intended full-product bundle separately from the first component's deliberately narrow boundary.

Twelve specialist investigations and an independent adversarial review cover planning, scheduling, storage, FFI, portability, footprint, validation, current Vive, distributed effects, vector/text search and plugin execution. The [research index](research/defradb-2026-10-25/README.md) contains the full memos, source references and compact measurement provenance. No new full database builds, benchmark runs, or Vive integration tests were performed. Exact-head upstream CI was inspected separately, and targeted semantic probes ran its prebuilt `super-dev` CLI in isolated local memory-backed nodes.

## 2. The actual architecture

### Go

The Go query path parses and validates DQL/GraphQL, maps it into query structures, constructs and rewrites a plan graph, initializes stateful nodes, and repeatedly pulls results. The common node interface is `Init`, `Start`, `Next`, `Value`, `Close`; the plan is not a pure immutable tree. Construction, expansion and optimization are interleaved, and execution nodes carry contexts, transactions, mutable cursors and references to other nodes. Root operations and the implementation called `parallelNode` iterate synchronously. [Node interface](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/planner.go#L35-L71), [parallel-node implementation](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/multi.go#L75-L164).

Some graph dependencies are implicit. A DAG scan must run after a document scan has established the document ID. Shared scans track readers. Top-level aggregates can reference their owning top-level node and use a recursion guard. A direct translation into concurrent tasks would not preserve these dependencies. An arena of immutable plan descriptions plus separate mutable execution frames is a reasonable future design; it is a proposed refactoring, not the current Go representation.

Go's index choice is mostly heuristic: usable filter indexes are sorted by name, and the main selection priority is filter, relation ID, then ordering. A comment points to the still-open cost-selection issue. The language port must not silently replace this policy with Rust's different policy and call the result an implementation-language comparison. [Index selection](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/index_helpers.go#L80-L118), [priority](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/index_helpers.go#L192-L238).

### Rust

Rust has a similar parser → mapper → planner → pull-node path, with `Box<dyn PlanNode>` and asynchronous node methods. It also has a distinct request-placement layer, a thread-per-core worker pool, transaction-owner machinery, a network-edge runtime and Regolith storage. These are separate migration boundaries.

```mermaid
flowchart TD
    API[HTTP / C FFI / embedded / Postgres] --> PREP[Rust parsing, authority and remote-input preparation]
    PREP --> PLACE[Request placement and transaction owner]
    PLACE --> RUN[Worker-local query execution]
    RUN --> PLAN[Planner and index-probe policy]
    PLAN --> EXEC[Stateful pull operators]
    EXEC --> STORE[Regolith snapshots and transactions]
    EXEC --> EDGE[Network and Lens adapters]
    PLAN -. first migration .-> VIVE[Vive planning component]
    VIVE -. compact decisions .-> PLAN
```

`PlanNode` is mutable and single-task owned. Native code requires transferability where necessary, not simultaneous shared mutation; Wasm uses a different Send requirement. Current row storage is positional, with an optional slot around a JSON value: absent slot and JSON null are distinct states. Rust's explanation output may flatten a chain of joins into a `parallelNode` to match Go. An explain tree therefore is not a reliable description of physical scheduling. [Plan lifecycle](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/traits.rs#L16-L56), [query-engine investigation](research/defradb-2026-10-25/rust-planner.md).

### What “scheduler” should mean in the first port

| Component | Actual work | Initial migration decision |
| --- | --- | --- |
| Index choice | Eligibility, filter shape, estimates, order compatibility | First substantive synchronous port. |
| Index-probe policy | Select next probe and cap; consume an observation | Good state-machine port with Rust performing I/O. |
| Request placement | Choose document affinity or a load-based worker | Useful ABI exercise; too small alone to establish a planner port. |
| Query executor | Own nodes/cursors, pull rows, join, sort, close | Later: requires richer resource and asynchronous interfaces. |
| Worker runtime | Admission, local tasks, waking, deadlines, shutdown | Retain Rust until a measured reason and complete lifecycle tests justify replacement. |
| Storage transaction scheduler | Validation, retries, commit ordering and durability | Retain Regolith; unrelated to merely choosing a worker. |

## 3. A concrete first port

### 3.1 Move real index decisions

Begin with Rust's index eligibility, shape scoring, selection and order compatibility, preserving its current behavior. Keep Rust's parser and schema resolver; lower their structures mechanically into a typed view. Vive should own the recursive condition analysis and actual planning policy. If Rust has already calculated eligible candidates and scores, a Vive `argmin` is only an ABI smoke test.

Use separate lanes when the baseline itself has a defect: one attributes translation changes against frozen behavior; the other checks the independently intended query semantics and any explicit correction. Preserve evidence of the old behavior without making it a permanent language rule. Do not silently fix an optimizer defect and attribute the changed result or speed to Vive.

The current selector prefers the smallest estimated count **only when every usable index has an estimate**. Otherwise it falls back to shape. A tie in count and score keeps the first input candidate. Go's name-sorted tie behavior is different. Composite-field position, equality/IN/range distinctions, unique-index bonuses, and the first uncovered field affect scoring. Preserve these decisions before experimenting with a new optimizer. [Selection and scoring](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L334-L443).

A selected candidate is not yet a certified executable scan. Filter-to-scan translation can reject it and fall back to a full scan. JSON, null, array and residual-filter rules must move with that translation when the port grows to full access-path planning. Do not let an intermediate ABI claim a stronger property than the function establishes. [Fallback conditions](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L13-L88).

The final host wiring matters too. Attaching a residual filter clears the scan's early limit and offset because candidate entries have not yet been filtered. Root and child planning paths also have different index-selection orchestration. The first port should replace named helper behavior at its existing call sites; a later unified planner must carry those context distinctions explicitly. [Residual-filter placement](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/index_scan.rs#L86-L96), [planner paths](research/defradb-2026-10-25/rust-planner.md).

### 3.2 Move the probe policy without moving async I/O

The estimator is already an instructive scheduling algorithm. It probes the shape winner first, starts with a cap of 32, reduces later caps to the best observed count plus one, and uses the 1,024-entry phase only if the first phase finds no exact count. An unavailable estimate discards the partial estimate set. Cursor pages skip estimation because their seek keys belong to the selected index. [Estimator](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L19-L139).

Extract that policy as a transition function, not as a foreign Rust `Future`:

```text
step(probe_state, observation)
    -> Probe(next_index, cap, next_state)
     | Done(complete_estimates)
     | EstimatesUnavailable
     | Failed(error)
```

This is interface notation, not implemented Vive syntax. Rust owns the snapshot, awaits the existing fetcher, and passes the observation back. The state makes ordering, saturation, completion, unavailable estimates and actual errors distinct. Preserve the source's swap-to-front ordering of candidates, including the resulting order of later probes. A result equal to its cap can mean exhausted probe work, including empty branches, rather than a cardinality lower bound. A current mock-fetcher fixture with a configured 5,000-entry index and a one-entry alternative reports 33 counted entries in its preliminary probes. This is a checked-in policy expectation, not a physical-I/O measurement. Preserve that behavior as a first differential fixture; an algorithm improvement must be measured separately from translation. [Probe regression tests](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate_tests.rs#L117-L198).

### 3.3 Keep the boundary small and synchronous

The first interface should contain typed borrowed tables:

- A structurally translated filter tree, with field IDs, operator tags and value references.
- Index descriptors and ordered field lists; candidate order must remain intact.
- Order terms and directions.
- Optional count observations associated with the exact collection/filter being planned.
- A caller-owned result containing selected index ordinal, reverse direction and the precise properties established by this pass.

The host adapter may intern names, expose array spans and validate representation. It must not perform the condition extraction, eligibility, scoring or order proof that the experiment claims to move. Use one coarse call per planning decision, not JSON serialization or one foreign call per AST node.

Give the synchronous call an explicit operational budget: total input nodes, index candidates/fields, scratch/output capacity and permitted traversal work. Depth and per-level width alone do not state a practical total bound, and current query limits can be disabled. Budget exhaustion must return a declared result. An asynchronous caller cannot enforce a prompt deadline by dropping a synchronous call that is still running.

Equalize admission across the Rust and Vive controls. A live hybrid should route an input beyond the component's representation/work budget to the retained Rust path unless the product already defines the corresponding query error. Narrowing the accepted query domain is not semantic equivalence or a performance improvement.

Native inputs remain owned and immutably borrowed by Rust for the synchronous call. Return an ordinal into that input or copied stable IDs, not an escaping Rust reference. Do not return a plan containing pointers into a temporary query unless its ownership explicitly retains that query. Caller-provided output and scratch space can make allocation cost visible. If the output becomes variable-sized, use an owned result with exactly one documented release path.

Use generated C-compatible layouts and `extern "C"` shims as the initial connection. Rust `Vec`, `String`, trait-object, enum and `Future` layouts are not a portable foreign interface. Borrowed native pointers cannot simply become pointers into browser Wasm memory; the browser needs a corresponding linear-memory adapter. The semantic contract can be common while the physical adapter differs. [Rust FFI guidance](https://doc.rust-lang.org/nomicon/ffi.html), [detailed FFI design](research/defradb-2026-10-25/ffi-portability.md).

### 3.4 Acceptance before expansion

Compare three paths: direct Rust, Rust through the same C-shaped adapter, and Vive through that adapter. This separates the language implementation from packing/call overhead. Stage 1 requires equal candidate identity/absence, ordering facts and errors on the same inputs; the unchanged Rust orchestration and scan converter consume those results. Stage 3 additionally compares scan bounds and residual requirements. Execute the resulting plans in the unchanged Rust engine against independent fixtures at both stages.

Include missing estimates, zero and capped counts, ties, empty candidates, mixed ordering directions, equality-fixed prefixes, nested AND/OR, JSON null/missing, array operators, cursor pages and wide composite indexes. Check both supported scan translation and correct fallback. Do not equate identical explain text with correct runtime behavior.

The central access-path property is **candidate completeness**: every row satisfying the original predicate must be present before residual filtering. Residual filtering can remove extra candidates but cannot restore omitted ones. Also preserve document identity and the multiplicity promised by the query: a complete candidate set can still duplicate results. Ordering and cursor pagination need their own checks, including stable continuation on an unchanged snapshot and the documented policy for tied keys. Do not impose a new total order where the API leaves ties unspecified.

Early limits require a stronger condition: every downstream row-dropping stage, including authorization, must be accounted for, and the limit must count visible result rows at the appropriate stage. Empty-array universal predicates, timestamp-looking strings, and denied early rows in an ordered query are concrete regression families identified by the [adversarial review](research/defradb-2026-10-25/adversarial-review.md). A useful semantic witness therefore checks membership, multiplicity, order and page continuation separately, rather than comparing only a set of IDs.

### 3.5 Reproduced counterexamples that change the acceptance plan

The source investigation led to five focused probes against the exact Rust source's prebuilt CI binary. They used one worker, in-memory storage, loopback HTTP, no P2P and no keyring. The before/after tests used the same collection and stored data; unfiltered queries and index-fetch counters provided controls. These are application executions, not performance measurements or a full parity suite. [Commands and raw evidence](research/defradb-2026-10-25/semantic-probes.md).

| Case | Observed behavior | Language/design consequence |
| --- | --- | --- |
| Twelve covered fields in a composite index | Eleven-field prefix query succeeds; including the twelfth produces HTTP 500 and a caught unsigned-subtraction panic. The next query succeeds. | Preserve host survival and distinguish arithmetic failure from a process trap; decide any scoring correction separately. |
| Empty array with `_all: {_gt: 100}` | Before adding an index, the empty array and `[101]` match. After indexing the same field, only `[101]` matches; the stored rows still exist. | Candidate completeness needs an independent semantic oracle. A residual predicate cannot recover a row excluded by the index. |
| Integer comparison above `2^53` | `9007199254740993` is stored and selected by equality, but `_gt: 9007199254740992` misses it with and without an index. | Carry exact integer meaning through comparisons; converting typed integers to a float is a semantic change. |
| Timestamp-looking values in a `String` field | Equality to a different string representing the same instant matches without an index, then returns no rows after adding one. Exact-text indexed equality still works. | The predicate and key comparator must implement the same declared policy. String and DateTime meaning must not be inferred inconsistently from content. |
| Ordered limit before access filtering | An anonymous caller's `ORDER BY name LIMIT 1` returns its visible row before indexing, then an empty result after indexing. Unlimited and owner controls still see the appropriate rows. | A limit must count rows after every required membership filter, including authorization; index ordering alone does not justify pushing it down. |

These results make frozen Rust an essential translation control but an insufficient sole correctness oracle. The indexed/unindexed discrepancies are independently observable even without comparing to Go. The access-filtering probe returned no unauthorized row; its observed failure was incorrect truncation. General type safety cannot establish these query laws automatically. Numeric domains and explicit conversions address one class of mistake; candidate completeness and legal limit placement require database-specific invariants and independent tests.

Narrow tests compiled the current Go source's original comparison helpers through a temporary test overlay. With Go 1.27.0 they preserved exact `int64` ordering above `2^53`, treated the different timestamp-looking strings as unequal, and made `_all` over an empty array true. These are independent helper-level controls, not a claim that the full Go HTTP/GraphQL path was exercised. [Go helper evidence](research/defradb-2026-10-25/go-helper-probes.md).

An independent Vive Core review subsequently added a sixth defect family with the same exact-head CI executable. Three adjacent Float64 values x=`0.5`, y=`0.5000000000000001`, z=`0.5000000000000002` match x/y, x/y/z, and y/z respectively under unindexed equality; adding only their index reduces each query to its exact stored value. The unchanged-data and execute-explain controls establish another index-invariance violation. Since the unindexed relation is nontransitive, no single exact canonical key can represent it as key equality. Approximate semantics require covering candidates plus a residual, or fallback; choosing exact semantics would be an explicit product correction. [Independent experiment and raw evidence](research/defradb-2026-10-25/independent-controls.md).

That review also localized the authorization issue: ordinary `limit`/`offset` underfills after indexing, while its tested cursor pages correctly return the two visible rows with accurate `hasNext`. A tied-key control visits four document IDs exactly once. These positive controls prevent generalizing one failure to all pagination APIs; they do not establish correctness under concurrent mutations or every cursor configuration. The supplied finite-list model explains why candidate completeness suffices only when ordering and occurrences are already preserved. It is a study model, not a certificate for physical scans.

## 4. What the workload requires from the language

### Typed data without compile-time schema explosion

Records, closed alternatives, pattern matching, typed slices, strings/bytes and optional values are immediate needs. Database schema is runtime data. The language should type `IndexDescriptor`, `FilterNode`, `Value` and `PlanNode` without compiling a new machine-code family for each user collection, schema version or field name.

Use ordinary runtime field IDs and schema descriptors. Keep nominal distinctions between a document ID, a block CID, an index ID and an array offset even if their physical representation is shared. Schema epoch and index readiness are runtime validity facts; a type can carry an opaque validated handle without turning each epoch into a generic specialization.

The value model must preserve at least three different facts: a field can be absent; its value can be null; an array can contain null elements. Native representation, persistent encoding, GraphQL JSON and canonical content-addressed bytes are separate boundaries. A single `Option<T>` or generic serializer cannot silently define all of them. [Value and codec investigation](research/defradb-2026-10-25/storage-semantics.md).

### Ownership with practical borrowed views

Use unique ownership and arenas as the baseline, plus explicit shared immutable owners where needed. A parse/plan arena can make short-lived graph allocation cheap and allow one plan owner to release the entire graph. Keep large buffers and long-lived caches outside an arena whose lifetime would retain them unnecessarily.

Temporary access and terminal responsibility are distinct. A row view belongs to a cursor position; advancing or closing the cursor invalidates the view even when the allocation survives. A scan's cursor may also keep the transaction alive and prevent commit. Zero-copy must therefore state what is retained and until when, not just count avoided copies.

Rust currently has a scoped fetcher adapter that erases a borrowed fetcher's lifetime into raw data/vtable pointers to satisfy an owned trait-object interface. That is direct evidence for useful lifetime-preserving interfaces, not evidence that every planner object should become globally shared. Vive should express a plan parameterized by the borrow's scope, or return only owned/stable plan data. [Scoped fetcher](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/fetcher.rs#L14-L86).

### Error results and traps must have different contracts

Expected query failures belong in typed results. They include bad values, unsupported operators, exhausted configured budgets, unavailable external inputs and failed cleanup. `QueryResponse` can carry both data and errors, so the database's public result is not simply `Result<AllRows, Error>`.

A checked arithmetic trap is not interchangeable with a recoverable database error. Rust's worker and FFI boundaries can catch Rust panics; a C trap in Vive's current scalar backend may terminate the host process. Before embedding, either prove the operation cannot trap in the admitted domain or lower an expected failure into a declared result. Do not claim a size saving by removing unwind machinery while changing host survival behavior. [Response structure](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/executor.rs#L117-L166), [FFI investigation](research/defradb-2026-10-25/ffi-portability.md).

An instructive finding is the selector's `10 - i as u32` contribution for covered composite fields. A twelfth covered field reaches unsigned subtraction underflow; the public field list is not intrinsically bounded to eleven. The focused CI-binary probe reproduced its caught panic. A new type spelling does not solve it. The implementation needs an explicit admissible range or scoring policy, and its error behavior must survive the boundary. Do not silently “fix” it by switching to wrapping or unbounded integers inside a supposed faithful port.

### Effects should describe permissions and replayability

A function called a query is not automatically pure: Go's lazy migration can transform a document and update stored state while reading it. Effects must follow actual operations, not GraphQL labels.

Use finite capability summaries for storage reads/writes, allocation, clock/random, network access, blocking and task transfer. Keep the mechanism in libraries. A transaction retry body should not freely make remote calls or draw new randomness. Rust already prepares external inputs outside retry attempts and memoizes the answer for the logical request. The language should make that separation easy to preserve.

Effects do not themselves establish transaction correctness. Regolith's projected reads return the whole value while validating only declared parts. A memory-safe function can still make a decision using a field it failed to register as a dependency. A typed projected reader or recorded field-access abstraction could prevent that mistake; merely adding `!{storage}` cannot. [Prepared inputs](research/defradb-2026-10-25/distributed-effects.md), [storage dependency contracts](research/defradb-2026-10-25/regolith-boundary.md).

Purity also does not automatically authorize reordering: two pure predicates can return different first errors, and a pure function can diverge or exceed its budget. Keep the compiler's optimization laws distinct from a permission summary and from the database's query-rewrite laws.

### Generics and dynamic dispatch should be choices with costs

Use reusable generic source interfaces without requiring full specialization for every schema or wrapper type. Representation-compatible shared bodies and explicit operation dictionaries are worth testing for containers, destruction and sorting. Preserve layout, initialized fields, destruction order, comparator behavior, error behavior and observable function identity where promised.

Keep concrete specialization for hot value kernels where measurements justify it. A shared body can reduce code while adding indirect calls and losing inlining; a dynamic plan node can reduce specialization while adding allocations. Neither strategy is universally best. The language should make both measurable and keep optional optimization independent of source semantics. [Footprint analysis](research/defradb-2026-10-25/footprint-performance.md).

## 5. Resource and concurrency contracts that ordinary async misses

Rust's pool sends a transferable constructor to a worker, then builds a worker-local future that need not be transferable. This is a useful distinction between **a message that can cross threads**, **a value that can be shared concurrently**, and **a task that must stay on its current worker**. A single blanket Send requirement for all async values would reject useful code or force unnecessary synchronization. [Pool submission](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/mod.rs#L314-L360).

Document affinity is a contention policy, not an isolation proof. On-worker requests may bypass another placement; stuck-worker recovery can reroute movable jobs; a local write and P2P merge can derive different routing keys. Regolith validation remains authoritative. An explicit transaction has an owner and a different placement contract.

The code has several deliberately different drop behaviors:

| Resource | What dropping or cancellation can mean | Required language/library distinction |
| --- | --- | --- |
| Ordinary task completion handle | Detach from continuing work | Handle lifetime is not task lifetime. |
| Cancel-before-start wrapper | Cancel queued work; running work continues | Admission and started states differ. |
| Service handle | Request service shutdown | Shutdown still has completion and resource obligations. |
| Transaction guard | Abandon or arrange cleanup | Cleanup may require work after the caller disappears. |
| Commit ticket | Submitted attempt can settle without its observer, including as conflict/failure | Cancellation cannot imply rollback or successful commit. |
| Borrowed I/O buffer | Storage may still be using it | Cancellation acknowledgement and buffer-reuse permission differ. |

Represent these as library protocols with typed states and returned obligations. Do not force one global async-drop rule. A failed or timed-out operation may return an owned pending/reconciliation state, and a local receipt must not be confused with an external durable result. [Runtime investigation](research/defradb-2026-10-25/runtime-scheduler.md).

Submission, decision, durability, visibility and observation are distinct states. A Regolith ticket can exist while an attempt is stalled or awaiting validation; its observer's disappearance does not withdraw that attempt. DefraDB can abandon an explicit transaction end before it begins, while an end already begun may land. A released visibility fence means settlement, including failure, and a missing transaction handle is not proof of rollback. A reconciliation result may authorize retry only when its negative answer rules out future late application. Regolith receipt sequences are epoch-local visibility positions, shared by some read-only outcomes, not durable unique attempt IDs. These are pinned source conclusions, not a new timeout experiment. [Storage-engine details](research/defradb-2026-10-25/regolith-boundary.md).

Use explicit stream-step alternatives too. Go's `(hasRow, error)` interface can represent both a row and an error, and current consumers do not all interpret that combination the same way. A library can choose `Yield`, `End` and `Failed`, or add an explicit row-with-diagnostic case when it is required. Exhaustive handling is preferable to independently interpreting two loosely related return values. This is a data/protocol design lesson, not a claim that every stream must use one universal error policy. [Go execution and cleanup analysis](research/defradb-2026-10-25/go-planner.md).

Async syntax also does not imply preemption. A node can await several ready rows and then perform a long synchronous sort. The worker polls cooperatively, and a deadline wrapper cannot interrupt a body that does not yield. A future executor port needs explicit work budgets/yield points and timer-lateness measurements. The first planner port can avoid this problem with a bounded synchronous computation.

Bound queues by both jobs and retained bytes. Resource acquisition order matters: Lens execution deliberately handles permits differently for batched and streaming paths to avoid circular waits. A queue length of ten is not a useful memory bound if each item retains an arbitrarily large document, snapshot or Wasm instance.

## 6. Storage, canonical bytes and numeric meaning

The database has several representations with different jobs:

| Representation | Contract that must survive a port |
| --- | --- |
| Runtime schema/value | Field kinds, presence, nullability, arrays and document relationships. |
| Local stored document | Efficient mutable state and per-field merge metadata. |
| Ordered index key | Lexicographic byte order must match query comparison semantics. |
| Canonical block encoding | Equal logical block content must produce the expected exact bytes/CID. |
| JSON/GraphQL response | API values, omitted fields, number formatting and errors. |
| FFI payload | The specific endpoint's ownership and encoding, not an assumed universal JSON format. |

Current Rust's local `DFV` stored-document format is distinct from its canonical DAG-CBOR blocks. Replacing one representation does not justify changing the other. A schema-blind CBOR roundtrip can turn a DateTime into text; the implementation explicitly restores the schema type before reindexing because the wrong index type marker can hide otherwise valid rows. Schemaless JSON numbers intentionally pass through floating-point semantics for Go-compatible canonical bytes. “Exact integers everywhere” would change this behavior. [Storage and codec evidence](research/defradb-2026-10-25/storage-semantics.md).

The algebra is equally specific:

- Int64 counter addition wraps modulo the machine width. It is associative under that contract, but applying the same delta twice still changes state twice.
- Floating counters use IEEE addition and can produce different results under different merge groupings.
- Last-writer selection uses priority and then serialized-byte ordering; host map order is not a substitute.
- Checked statistic accumulation cannot always be regrouped: an intermediate overflow may be observable even if a later operand would reduce the final sum.

Regolith's merge adapter permits some partial folds and explicitly refuses others. A compiler must not infer “safe parallel reduction” from the token `+`, from a type name, or from an unverified associative annotation. Use built-in exact semantics or validated library laws. Preserve parser rounding, signed zero, NaN handling, encoding width and byte order where the selected protocol requires them.

Query equality and ordering are also application policies. Rust compares two representable `i64` values exactly, uses an absolute epsilon for other numeric equality, and can compare differently spelled strings as the same timestamp. Its filter ordering treats a null document differently from a null filter operand and can return a type error. These are not general-purpose `Eq` or total `Ord` laws. The independent Float64 experiment above demonstrates nontransitivity in executed queries; a planner or generic container cannot assume this is a lawful hash-key equivalence. Keep exact language equality separate from named database comparison operations. [Query comparison implementation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L9-L119).

Read-only snapshots, deciding write transactions and unvalidated traversal hints should be different interfaces. `DefraLevel` is not a promise of blanket serializability. Ordinary scans and validated predicate/range scans have different conflict behavior; projected dependencies are another explicit contract. A small safe wrapper around these roles is more valuable than a language keyword that obscures them. [Regolith analysis](research/defradb-2026-10-25/regolith-boundary.md).

### Vector and text search sharpen the numeric requirements

Rust already contains substantial CPU kernels: scalar paths, x86 runtime selection among SSE2/AVX2+FMA/AVX-512, and separately enabled AArch64 NEON and Wasm SIMD128 implementations. Its vector kernels can read `f32` while accumulating in `f64`. Their contract includes partial-width unaligned loads, scalar tails and bounded numerical error across implementations. “Supports SIMD” is too vague a language requirement; the useful facilities are typed slices, explicit widening and FMA semantics, safe target dispatch, and layout-aware intrinsic libraries. Runtime vector dimensions remain data, not a reason to specialize the compiler for every collection.

The database needs several numeric policies at once. Public similarity returns cosine, negative squared Euclidean distance, or a dot product; internal distance routines use other conventions. Product quantization stores byte codes, builds `f32` distance tables, accumulates scores in `f64`, and can rerank using full vectors. K-means uses another mixed-precision policy with disjoint parallel output writes and ordered centroid accumulation. A single global fast-math setting would erase distinctions the application relies on. Separate exact encoding, permitted rounding error, deterministic tie rules and approximate-retrieval quality when validating a port. [Numeric and search investigation](research/defradb-2026-10-25/numeric-search-workloads.md).

Text has similarly separate contracts. The pinned BM25 tokenizer performs transliteration, Unicode lowercase conversion, segmentation, stopword removal and stemming; ordinary string ordering does not use that analysis. Keep text tables and dictionaries optional. Preserve the existing tokenizer through Rust interop initially. A later analyzer replacement needs a multilingual corpus and consistent reindexing of stored terms; UTF-8 validity alone is insufficient. These workloads justify optional numeric/text libraries, not a mandatory GPU runtime or a built-in search language.

## 7. Distribution and security are tests of general abstractions

Authority must travel as request data. Rust avoids a process-wide DID-to-token assumption because two simultaneous requests with the same identity can carry different bearer tokens. A request crossing a queue, callback or FFI boundary must retain its own identity, token and cancellation context. These are explicit values/capabilities, not implicit thread-local state that a new scheduler can accidentally lose.

A successful replication acknowledgement transfers durable responsibility. The receiver persists pending work before reporting success because the sender may remove its retry record. This is stronger than “the task owns the buffer.” A correct adapter must preserve the obligation through process failure and recovery.

Failure also does not imply no effect. Subscription operations can commit desired state before the transport catches up. The correct result may be “desired state stored, reconciliation pending,” not a generic retryable failure. Model the correlation between outcome and owned state.

Event delivery is another concrete divergence. Go's channel bus blocks while delivering to a slow subscriber. Rust's bounded raw subscriptions can drop events and track loss; coalesced state subscriptions expose resynchronization. A common language channel abstraction should make those policies explicit. Raw event history, current-state invalidation, reliable commands and best-effort telemetry need different delivery contracts. A generic `Stream<T>` does not establish any of them. [Distributed-effect investigation](research/defradb-2026-10-25/distributed-effects.md).

These are library and protocol concerns with language support for ownership, effects, tagged results and borrowing. They are not reasons to add built-in database transactions, distributed exactly-once execution or authorization syntax to Vive.

## 8. Interop and portability are product requirements

The existing C APIs are evidence of useful integration patterns, not a ready-made internal planner ABI. Go and Rust differ in option structures, handle representation, function names and allocation. For example, Go's transaction result uses an integer-sized handle while Rust returns an allocated transaction-ID string. A separately maintained Rust-FFI Go client bridges such differences.

Rust asynchronous FFI calls copy C strings before returning. Their terminal callback runs on a worker; synchronous reentry from that callback is constrained to avoid blocking/deadlock. Returned strings use Rust-owned allocations and must be released through Rust's exported release function. Go's `C.CString`/`C.free` path is not interchangeable. Every foreign declaration should carry these properties along with its physical signature.

There are several plausible Rust integration routes. A C-compatible shim is the first recommendation because it fits Vive's existing C lowering and yields an independently testable library boundary. Generating Rust source is a serious alternative: it can let Rust check a generated adapter and share its toolchain, at the cost of coupling compilation and interop to Rust's source/type system. It would still need an explicit mapping for Vive's ownership, arithmetic and failure semantics. Directly calling arbitrary native Rust symbols is unsuitable as the general contract because the Rust ABI has no stability guarantee. A Wasm boundary is useful for isolation, but copies and linear-memory adaptation make it a different experiment from native borrowing. [Rust ABI reference](https://doc.rust-lang.org/reference/items/external-blocks.html#abi).

For the first native component require:

1. Exact layout, alignment, length units and scalar representations.
2. Call-scoped immutable input borrows and declared output ownership.
3. No escaping borrowed pointer, panic/unwind across the foreign boundary, or hidden allocator substitution.
4. Explicit permission to block and the callback's execution-affinity contract when callbacks are introduced.
5. A structured error path for expected invalid input and budget exhaustion.
6. A build/link artifact that Rust can actually consume without embedding another mandatory runtime.

Portability is a matrix of **target × capability bundle**, not a single property named “written in Rust” or “compiled to Wasm.” Pure-Rust storage can still rely on OS threads, files, keyrings, network transports and runtime adapters. Browser OPFS fallback changes memory residency and durability; native immediate durability must not be silently asserted there. The pinned storage engine explicitly does not supply a bare-metal `no_std` database.

Keep target adapters separate: native Linux first, then a native target with different ABI/OS constraints, then browser Wasm under its actual storage and scheduling environment. WASI and bare browser Wasm are separate deployment profiles. ARM, Apple, browser and embedded support require execution evidence for the intended bundle, not just a successful target compilation. [FFI and target analysis](research/defradb-2026-10-25/ffi-portability.md), [Regolith target boundary](research/defradb-2026-10-25/regolith-boundary.md).

### A plugin target and a database target are different milestones

Lens provides another useful, smaller application boundary for Vive. It uses a custom wasm32 stream protocol: one-byte tags, a little-endian length and JSON bytes, with explicit nil/error/end-of-stream states. A transform may consume or produce several records and retain state through end-of-stream. It is not uniformly a one-row-in/one-row-out function. Vive could eventually emit such a module while the database remains Rust; that would validate Wasm authoring and transport ownership, not the native planner ABI.

For a database port, retain the existing Lens host initially. Its production factory sets memory, fuel and epoch limits plus run-to-completion admission limits; streaming admission differs, and the low-level constructor has different defaults. Guest memory limits do not bound host buffers, compiled modules or total process memory. Safe Vive source cannot replace validation and runtime limits for arbitrary third-party modules, and an infinite loop can be memory-safe. The compiler should support small optional plugin libraries while leaving the sandbox and admission policy in the host. [Lens ABI and sandbox investigation](research/defradb-2026-10-25/plugin-sandbox.md).

## 9. Size and performance: what the evidence supports

The exact-head upstream Performance artifact reports a default Rust CLI of **60,409,504 bytes** and a browser Wasm module of **11,828,667 bytes**. The Wasm number excludes its JavaScript/package assets. These are inventory observations, not feature-equivalent comparisons with Go or Vive.

That run reports planner medians around **1.2–5.5 microseconds** across its included shapes. Its aggregate platform timing flag is contaminated, even though the planner-specific load guard passed. Treat the values as scale orientation, not clean benchmark evidence or a regression verdict. They are enough to motivate measuring wrapper packing/copy costs: an expensive JSON bridge could consume the entire useful planning budget. [Exact-run evidence](research/defradb-2026-10-25/current-ci-metrics.json), [interpretation](research/defradb-2026-10-25/footprint-performance.md).

Earlier Vive work measured a 60,249,696-byte Rust default CLI, a 281,161,648-byte Go CLI, and a 196,310,904-byte stripped Go control. Different features and metadata make their ratios unsuitable as a language result. That work did identify substantial repeated destruction, sorting and task-wrapper bodies, making descriptor sharing a plausible experiment. Its symbol-family totals are not a prediction of removable bytes.

Choose the planner first for its tractable boundary and coverage of language mechanisms, not because this study proves it dominates end-to-end runtime or binary size. The whole query crate's footprint is not the footprint of a few selector functions.

The first port should measure:

| Question | Comparison that isolates it |
| --- | --- |
| What does the language implementation cost? | Same inputs and algorithm in direct Rust versus Vive; record selected plan, work, latency and allocations. |
| Does a new planning algorithm help? | Separate algorithm and language axes; compare each algorithm in both implementations where practical. |
| What does interop cost? | Direct Rust versus Rust through the identical adapter versus Vive through it. |
| Does sharing save code? | Same exported roots and functionality, shared versus specialized bodies; count dictionaries and indirect calls. |
| Does a complete product become smaller? | Matched capability bundles and full installed files/dependencies, not one archive or executable alone. |
| Does memory use improve? | Peak resident memory, allocator traffic and retained snapshots/arenas under the same queries and concurrency. |
| Is scheduling better? | Throughput, tail latency, queue delay, timer lateness and overload behavior at matched admission limits. |

Measure parse, plan, execute and response materialization separately before end-to-end conclusions. A benchmark called end-to-end may still use an in-memory store; a throughput label may count the corpus size even for a limited query. Read the benchmark fixture and denominator.

A hybrid process retaining the Rust executor and dependencies may grow initially. That is acceptable for an integration milestone but cannot be counted as a size win. Full savings require removing replaced roots and accounting for required dynamic libraries, assets, Wasm hosts and external services.

## 10. Current Vive: the work before a credible port

The numeric frontend implements domains, monomorphic local/private inference and signed-64 scalar C/Wasm transport. The System core implements a richer checked control/resource machine but its executable value universe is currently vacant/word/owner with word arrays. A separate value calculus proves properties of products, sums and opaque generics. Its existence is not yet an implemented record/union ABI in the native compiler.

The ordinary System C emitter currently produces a standalone entry with a closed resource boundary. It is not yet a general library-export mechanism receiving Rust-owned structured inputs. The core's unsigned word arithmetic and the frontend's checked signed arithmetic also need an explicit common semantic model.

The existing proofs are valuable foundations. They establish named properties of modeled machines under library laws. They do not prove arbitrary generated C, foreign-pointer validity, Regolith's concrete transaction behavior, scheduler fairness or full DefraDB compatibility. The next proof obligation is an application-facing composition: a concrete foreign wrapper, a checked body, and a returned value with preserved lifetime/error semantics. [Detailed readiness table](research/defradb-2026-10-25/vive-gap-analysis.md), [current domain frontend](18-domain-frontend.md), [systems core](../../core/README.md).

This does not require completing every experimental calculus before the first port. Select one minimal pipeline that can represent the chosen records, alternatives, borrows and result; connect its checking to native lowering; keep the other frontend as a control where useful. Avoid adding unrelated proof examples or adapter special cases that never meet in a running component.

### Compiler and toolchain priorities

Use the existing C backend as the first integration route, with one checked semantic IR defining numeric, ownership and failure behavior. Generate the C declaration, Rust wrapper and readable interface summary from the same closed contract. A different native backend is a later compile-time/code-quality experiment; it should not create a second set of language semantics.

Keep the compiler's module dependencies separate from the database's runtime plan dependencies. Both benefit from explicit interfaces, but a query plan's schema snapshot and a compiler cache's imported type/effect/layout contract have different validity rules. Public range, ownership, effect or layout changes must invalidate the appropriate compiled users; ordinary schema data should not force compiler specialization.

Make retained runtime roots inspectable from exports and imported capabilities. A pure planner should not acquire a scheduler, collector, crypto stack or Wasm interpreter merely because the broader language supports them. Conversely, count Rust shims, shared libraries and required host services when the application actually imports them.

Evaluate the authoring surface using real edits to these components: add an operator, preserve a residual filter, change a borrowed view, handle a missing estimate, and repair a cancellation path. Compare ordinary Rust with equally good API summaries. Count retrieval, diagnostics, repair and build work, not just the number of tokens in the final source. The [counterfactual analysis](research/defradb-2026-10-25/design-alternatives.md) sets out when to prefer improved Rust tooling over a new language.

### Core language versus libraries

| Put in the language/checked IR | Put in independently imported libraries/adapters |
| --- | --- |
| Records, sums, functions, control, typed spans | GraphQL parsing and the database's dynamic Value model |
| Ownership, borrows, transfer and resource-bearing results | Cursor, transaction, commit and subscription protocols |
| Explicit numeric families and foreign representation | Canonical CBOR, ordered keys, CRDT operations and collations |
| Closed effect/capability and callable-interface summaries | Worker pools, task queues, OS I/O and Wasm hosts |
| Separate checked results and traps | Retry preparation, reconciliation and durable acknowledgements |
| Generic contracts permitting shared or specialized lowering | Schema caches, hash maps, sort algorithms and plan arenas |

Do not require a new garbage collector, scheduler, JIT, global effect-handler runtime, higher-kinded type system or compile-time database schema for the first port. Add more expressive mechanisms when a real component cannot be represented cleanly, with a competing simpler design and an acceptance test.

### Two provisional rules worth revisiting

The existing specification's blanket restriction on transferring mutable borrows should become a rule about **scoped exclusive lending**: permit a disjoint or exclusive loan when the child cannot escape and the parent cannot reuse it until join. This is a later execution requirement, not a prerequisite for the first synchronous planner.

The proposed universal cleanup-error combination should become a **library-owned outcome policy**. The language must preserve responsibility and make cleanup failures observable through the declared channel, but a database may preserve a primary query error while recording a secondary close failure. Automatically replacing every such result with one universal error wrapper would change existing APIs. The [18-decision ledger](research/defradb-2026-10-25/language-decisions.md) maps these proposed revisions and the confirmed design directions to existing requirement IDs; it does not modify their implementation status.

## 11. Implementation sequence and stopping gates

| Stage | Concrete deliverable | Gate before proceeding |
| --- | --- | --- |
| 0. Connect the implementation | One checked IR path for records/sums/spans/results and a generated native library entry | Rust passes structured inputs to a real checked body; ownership, invalid representations and recoverable errors are tested. |
| 1. Pure planning | Eligibility, shape selection and order compatibility in Vive | Exact policy differential tests, adapter-control measurements, unchanged Rust execution of selected plans. |
| 2. Probe scheduling | Explicit estimator state machine, Rust-owned I/O | Same probe order/caps/results; unknown and cancellation paths retain/return state correctly. |
| 3. Access-path planning | Filter-to-scan translation, bounds, residuals and cursor constraints | Existing index/filter/pagination regressions plus generated small data produce the same observable outcomes. |
| 4. One execution operator | A simple filter/projection or limit with a host cursor | Row loans, early exit, end/error/cancel and close are correct; complete error envelope preserved. |
| 5. Stateful data slice | Ordered-key codec, then canonical blocks and selected merge behavior | Exact bytes/CIDs, lawful merges, duplicate-delivery and crash/reopen tests at pinned semantics. |
| 6. Runtime policy experiment | Admission/placement policy behind the Rust executor | No stranded permits, preserved transaction ownership, one/many-worker tests and measured tail behavior. |
| 7. Product migration | Broader components and removal of replaced dependencies | Matched complete bundles, raw APIs/FFI, mixed nodes, migration/recovery and real target execution. |

Stages are evidence gates, not a promised schedule. Stage 1 is valuable even if the total binary grows. Stage 2 does not imply that Vive has replaced the worker runtime. Stage 5's successful arithmetic does not establish a complete CRDT. Stage 7 alone can support a full-database size/performance claim.

## 12. The acceptance system should shape the language

Keep frozen Rust, hybrid Rust/Vive, and the explicitly selected Go compatibility runtime as separate lanes. Add a current-Go lane for drift. Reuse independent Go/Rust query fixtures and add raw HTTP, CLI and C-ABI checks where the existing harness normalizes differences away.

Current Rust exact-head CI ran substantial native, Go-compatibility, one-worker, conformance and browser tests successfully. It does not run every possible configuration or the entire Go FFI corpus in that workflow. Five Go ACP tests are explicitly excluded from the selected compatibility step. The native client also normalizes CLI output to data JSON, so its equality check does not establish whole response/exit/FFI equivalence. [Executed evidence and limits](research/defradb-2026-10-25/parity-validation.md).

The highest-value regression families are:

- **Rewrite legality:** filter after migration; keep parent selection separate from projected-child filtering; preserve every residual conjunction.
- **Value semantics:** absent/null/array distinctions, invalid ordered comparisons, numeric boundaries, parser rounding and canonical bytes.
- **Ordering:** equal keys, stable ties where required, reverse scans, offsets/limits, cursor index identity and metadata changes.
- **Authority:** same identity with different request tokens; denied rows through joins, aggregates, subscriptions and commit queries.
- **Resource completion:** early exit, source error, callback reentry, cancellation at admission/start/commit, cleanup errors and shutdown.
- **Storage promises:** projected read dependencies, range phantoms, active cursor at commit, durable acknowledgements and restart recovery.
- **Deployment:** actual feature bundle, generated foreign layout, allocator ownership and per-target execution.

A compiler proof, a model check, a passing isolated kernel, an exact-head upstream workflow and a feature-complete hybrid deployment establish different things. Preserve that distinction in the language's own tools and reports. The useful goal is not to declare the design safe in general; it is to make the next real component easier to express, verify, measure and replace.
