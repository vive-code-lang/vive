# Rust query planning and the first Vive port

Research snapshot: 2026-10-25. Repository: `sourcenetwork/defradb.rs`, commit `76e33a06a85d4e5108a59f2aac92070df70e51de`. The initial research below is source inspection against that commit. A later, separate execution pass confirmed five defects using the exact-head prebuilt CI node; see the execution addendum and [semantic-probes.md](semantic-probes.md). No database/compiler build, release-profile measurement or full-suite validation was performed for this memo. Source evidence and focused execution evidence remain distinct.

## Recommendation

Port the **pure, schema-aware index planning kernel and its adaptive probe controller** before porting executable plan nodes or the worker runtime. Leave GraphQL parsing, collection/snapshot acquisition, authorization, actual index probes, storage I/O, and execution in Rust. Vive should return an explicit scan descriptor and a residual predicate, not a Rust trait object or future.

An index-ranking function supplied with precomputed scores is a useful ABI smoke test, but too small to validate the proposed language. The substantive slice includes condition interpretation, index eligibility, null/JSON/array fallbacks, equality-prefix and range construction, ordering compatibility, and residual-filter requirements. The probe controller can be a pure step machine which asks Rust to perform one bounded probe, receives the outcome, and selects its next step. That gives the scheduler idea a real initial application without inventing an async FFI.

## There are several different things one might call a scheduler

1. **Physical query composition:** `Planner::plan_with_index_info` builds a tree of mutable `Box<dyn PlanNode>` values. The execution contract is the Volcano pull model: `init -> start -> next* -> close`; `value()` borrows the current document. [R1], [R2]
2. **Request placement:** `PooledExecutor` puts single-document writes on a keyed worker and other requests on the least-loaded worker. Explicit transactions are delegated to the registry that owns their placement. Network preparation happens before entering the pool. [R3], [R4]
3. **Worker execution:** the `workers` crate implements the actual pool, completions, timers, and task execution. It is not the query planner. The query boundary accepts a `Send` closure but permits the future it constructs to be local to the destination worker. [R3]
4. **Bounded concurrency inside an operator:** `PermissionFilterNode` holds up to 16 permission futures in `FuturesOrdered`, so requests can overlap while rows retain source order. [R5]
5. **Adaptive probe ordering:** index selection probes candidate scans with a first cap of 32 and a later cap of 1024; candidate order and known small counts reduce later work. This is a compact sequential decision controller. [R6]

A `parallelNode` in EXPLAIN is not evidence of a parallel physical runtime. Rust physically chains join nodes, then `flatten_join_chain` renders them as Go-compatible sibling `parallelNode` entries. Root selections are driven in a plain sequential loop. Go-agent cross-check: Go's similarly named node also loops its children and implements coordinated data fan-out, rather than spawning parallel jobs. Preserve three separate notions: dependency graph, displayed plan, and execution placement. [R7], [R8]

## The request-to-result path

The ordinary embedded API builds a `QueryRequest`, adds default identity context, and reaches a `QueryExecutor`/`PooledExecutor`. The runner's `run_prepared` either uses a cloned prepared parse or invokes `parse_request_with_limits`. `ParsedOperation` is an owned sum type for queries, mutations, subscriptions, or introspection. The GraphQL parser has temporary AST lifetimes, but the mapped `Select` contains owned strings, vectors, filters, and nested requestables. Exporting the third-party AST ABI would be unnecessary coupling. [R9], [R10]

Standalone queries first attempt `TransactionRegistry::read_as`: a snapshot owned by a worker. `run_turn` borrows transaction handles, validates against that transaction's collection provider (including uncommitted schemas), applies node access checks, and executes. A remote dependency ends the attempt; the statement is undone, the edge fetches the input, and the next attempt uses the same request-local memo. Thus planning context is a snapshot plus request identity/capabilities, not merely a collection name. [R11]

Query execution does not have a single universal builder. `execute_select_internal` recognizes system collections, encrypted search, CID time-travel and version queries. Then it validates the collection and chooses:

- a simple path, which can eagerly fetch IDs through an index and build a smaller plan;
- the full planner for relations, relation filters/orders/aggregates, secondary relation IDs, an order-providing index, OR index scans, similarity, BM25, views, or cursor pagination;
- special aggregate paths with their own decision rules.

These branches matter for a staged port: replacing only `Planner::plan_with_index_info` will not replace all planning behavior. A common pure decision kernel should be called from both simple and full paths. [R12], [R13]

For the full planner, the main ordering is:

```
collection snapshot + mapped Select
  -> view branch, or scan mapping / filter preparation
  -> vector eligibility, otherwise point/index/full scan choice
  -> searchable-encryption filter when needed
  -> selected and filter-only relation joins
  -> projection / post-join complex filter
  -> similarity / BM25 / deferred computed-alias predicates
  -> permission filter
  -> grouping / aggregates / ordering / limit
  -> cursor wrapper where requested
```

The runner then calls init/start, repeatedly pulls and renders rows, captures execution information and cursor page metadata, and calls `close_after`. Some semantics still occur after this tree: relation aggregate processing, relation-local BM25, removal of filter-only fields, and deferred relation limits. A language rewrite cannot treat the visible plan alone as the full meaning of the query. [R2], [R14], [R15]

## A concrete query trace

Consider an active collection with `name: String`, `age: Int`, and a descending index on age, queried as `{ User(filter: {age: {_gte: 18}}, order: {age: ASC}, limit: 2) { name } }`. This is a source-derived trace, not a newly executed example:

1. The parser produces an owned Select; its mapping must also contain the age needed for ordering even though the user only selected name. A separate render mapping prevents that hidden age from leaking into output.
2. An order-supporting index forces the full planner path. Index analysis recognizes a lower-inclusive range and reverse traversal of the descending index.
3. The returned initial scan parameters may carry `limit=2` because the index provides ordering. Attaching the residual filter clears that limit and offset: the source emits candidates, not final authorized matches.
4. The selected chain is IndexScan -> Select/projection -> optional PermissionFilter -> Limit. No full OrderBy materialization is necessary when the index ordering is valid.
5. Permission work can have up to 16 requests in flight while preserving source order. The Limit counts allowed rows; it cannot stop after the first two unauthorized candidates.
6. The runner renders name only, collects the result array, and closes the plan. A row-by-row stream underneath does not make the final HTTP/embedded response a streaming JSON API.

The lesson for the port boundary is that initial `IndexScanParams`, final effective scan parameters, row ordering, authorization, and the rendered response are distinct artifacts. Compare them at the stage where their contracts actually apply. An exact match at the first stage is insufficient evidence of a correct executor port.

## Decisions the source makes unavoidable

### 1. Dynamic schema data needs closed unions and explicit representations

`Select` is a recursive owned tree. `IndexScanType` distinguishes ExactMatch, PrefixScan, RangeScan, InScan, and OrScan. Values include scalar types, optional values, arrays, JSON leaves and paths. This is an ADT-and-container workload, not an arithmetic language with some foreign calls attached. [R10], [R16]

The execution row is `Vec<Option<serde_json::Value>>`. The outer `None` is an absent/unloaded slot; `Some(Null)` is a present null value. An empty restriction list also differs from an absent restriction: `ScanNode::with_doc_short_ids([])` must yield no rows. Vive's option types, FFI tags and optimizer must retain these distinctions. A universal nullable pointer cannot faithfully represent all of them without an explicit convention. [R17]

Query schemas are runtime data. Vive should permit runtime field IDs, relation paths and tagged values without requiring one monomorphized executable per collection schema. Compile-time types can express ownership and safe representation; schema-dependent facts should be calculated by the planner and recorded in a small plan descriptor. They do not magically become compile-time truths.

### 2. Representation is determined by the schema, not JSON shape

A JSON string can mean String or DateTime; an input number can require Int, Float32 or Float64 index encoding. `normalize_for_index_field` rounds/converts to the declared index field kind, and cursor conversion explicitly consults schema metadata. Applying a width or numeric-family inference solely to JSON values would change lookup bytes. [R18]

Further, the query evaluator's equality is not a general-purpose language equivalence: integer pairs are exact, mixed/float pairs compare `abs(a-b) < f64::EPSILON`, and strings can compare as RFC3339 instants. Ordering converts numeric values to f64 and is asymmetric for null inputs. These compatibility semantics belong to an explicit database comparator; they must not be silently replaced by Vive's built-in Eq/Ord, optimized with equivalence-law assumptions, or used as a hash-key equality without separate justification. [R19]

### 3. Index use is a correctness decision before it is a speed decision

`should_fallback_to_full_scan` deliberately rejects some apparently indexable conditions. Examples include nested JSON `<= null` (missing leaves), root JSON `!= null` (empty objects/arrays), root JSON LIKE, nonnumeric JSON inequalities whose normal evaluation should report a type error, and some array equality shapes. A scan that returns a plausible subset is still wrong if it suppresses a required error or omits absent values. [R20]

Composite index ordering can ignore scalar equality-fixed fields but cannot ignore membership/range or nested JSON predicates. All order directions must align or all reverse; mixed direction reversal is invalid. Candidate ranking prefers smallest estimated count only if every eligible candidate has a count; otherwise it falls back to shape. Equal counts use shape; equal shape preserves the first candidate. Candidate input order therefore belongs in the behavioral contract. [R21]

The index planner must also preserve residual predicates. `IndexScanNode::with_residual_filter` clears the underlying fetch limit and offset, because candidate entries are counted before filtering. The permission filter must precede aggregate/limit output, and permission completion may be concurrent but result order is retained. `take(k, filter(rows))` cannot become `filter(take(k, rows))`. [R22], [R5]

### 4. The best language feature here is a checked borrowing boundary

`Planner` stores `Arc<dyn DocFetcher>`, but its caller often has only a query-scoped `&dyn DocFetcher`. `FetcherWrapper` erases this borrow into raw data/vtable pointers, reconstructs the trait object with `transmute`, and supplies unsafe Send/Sync implementations. Its comments state that lifetime validity is maintained by caller scope rather than the compiler. This is concrete evidence for region-scoped interfaces and borrow-preserving existential values. It is not evidence that foreign trait objects should be exported as two words. [R23]

The desired Vive property is: a plan may retain a query-region borrow while it exists; the plan cannot escape that region; an asynchronous call cannot outlive the captured provider. An opaque Rust host handle can encode the boundary in the first pilot, with all borrowing confined to one synchronous planning call. Later executor work needs a lifetime-aware host handle or callback scope, not a cast to an effectively static pointer.

### 5. Single-owner async state is different from globally shareable state

`PlanNode` and `DocStream` are driven through `&mut self` and deliberately need not be Sync. Native nodes may be transferred between threads; browser nodes do not require Send. A blanket 'all async objects are thread-safe' rule would retain locks and atomics needlessly and rule out useful browser-local objects. [R1], [R24]

Separate in the language/runtime interface: movable-to-another-worker, callable-from-many-workers, and local-to-this-worker. A worker-submission closure can be movable while constructing nonmovable state after arrival. None of this requires shipping a Vive executor with a synchronous planner library.

### 6. Resource completion is not memory reclamation

`close_after` exists because Drop cannot await; plan close can flush deferred Lens migrations. It explicitly preserves a body error over a secondary close error. `DocStream::close` has the same early-exit obligation. A GC, ARC, or ordinary destructor cannot discharge this protocol by reclaiming memory. [R25], [R24]

Vive needs a way to express an awaited terminal operation owned by a structured scope. Normal success, empty result, init/start failure, pull/render failure, early limit, external cancellation and shutdown all require defined behavior. Source inspection shows the normal/error helper; it does not prove that every cancellation path closes a plan. Existing proof material likewise does not establish full planner correctness: `proofs/survey/query-plan.md:34-41` calls ordinary plan/index code integration-tested plumbing, `proofs/README.md:78-79` parks index-extraction determinism, and `proofs/README.md:158` marks order-preserving encoding as a boundary that query sorting can hide. In fact, the worker timeout helper returns when its deadline wins and drops the inner future; this makes cancellation cleanup a mandatory validation case before porting execution. This memo does not claim a reproduced resource leak. [R26]

### 7. Copying and allocation are visible optimization targets, not measured bottlenecks

The present row representation is heap-rich; `LimitNode` deep-clones a row even though it is a pass-through operator, order buffers clone rows, and groupby materializes input. The runner finally collects JSON output into a Vec. 'The storage scan streams' does not imply the entire query uses constant memory. [R27]

A promising Vive executor model is a movable row buffer for pass-through nodes, a lending view while reading it, and explicit retention at fan-out, async permission checks, sorts and groups. That allows move/reuse without pretending all data can remain borrowed. Compare it with immutable shared row payloads and region allocation; do not mandate reference counting globally because some operators retain rows. A closed operator enum/descriptor can share one implementation body, while optional specialization targets measured hot kernels rather than every schema.

### 8. Real arithmetic failure makes numeric-domain work concrete

`score_index_for_filter` adds `10 - i as u32` for consecutively covered index fields. At the twelfth covered field (`i == 11`) this unsigned subtraction underflows. The release profile enables overflow checks. Public `IndexDescription.fields` and `with_field` permit arbitrary length; field-level SDL includes also build an arbitrary vector, and the inspected collection/index validators contain no width bound. This established a source-level reachable public-API failure and a likely SDL path. The later exact-head CI-binary probe accepted the schema and reproduced HTTP 500 with the subtraction-overflow panic; the worker caught it and the node survived. See the execution addendum. [R28]

The proper design response is not to globally switch arithmetic to wrapping or unbounded integers. The ranking algorithm needs an explicit policy for long indexes (for example a saturating position bonus or a lexicographic score); a bounded ordinal type would make `10-i` require evidence or a policy. That is an unusually good real workload for Vive's current domain-directed arithmetic experiments.

### 9. Source compatibility is not the same as preserving intended semantics

The strongest first-port oracle is **indexed execution versus an exhaustive scan over the same snapshot**, with public errors and ordering compared as well as rows. For a predicate p, the essential candidate guarantee is: every row for which reference evaluation returns Match must be included among scan candidates. Residual filtering can remove extra candidates; it cannot recover a missing one.

A source-derived counterexample identified during this review is `_all: {_gt: 100}` on an empty array. The evaluator explicitly returns true for an empty array (`mapper/filter/eval/operators.rs:223-233`, unit test `filter_tests.rs:1083-1095`). Index creation encodes empty arrays as a Null marker (`db/src/index/manager/value_extraction.rs:119-130`). Yet first-field `_all` is eligible for numeric range scanning (`conditions.rs:194-205`), producing a lower bound Exclusive(100) with no `_all` fallback (`filter_to_scan.rs:154-179`). The simple query path fetches only the chosen index's candidate IDs (`runner/query/simple.rs:68-106`). The inspected path therefore appears to omit the empty row that a scan would match. This source-derived completeness defect was subsequently reproduced against the exact-head CI binary before and after index creation; see the execution addendum.

A second source-derived issue concerns an order-only index with a finite limit and an ACP-protected collection. With no scalar residual, `order_index_scan_params` keeps the limit (`builder/index_methods.rs:109-115,178-195`); the permission wrapper is above the scan and does not remove it. Bounded scans fall back to the materialized index path (`db/src/read/index_stream.rs:26-32`), whose collector applies that limit before authorization (`db/src/read/doc.rs:307-350,451-469`). If those first candidates are denied, later permitted rows may never be considered. This was independently traced by the adversarial reviewer and subsequently reproduced against the exact-head CI binary; see the execution addendum. Early-stop legality must account for every downstream row-dropping operator, including security filters, rather than checking only scalar residuals.

Separately, the Go planner agent found that Go integer comparison retains int64 precision while Rust's generic numeric ordering converts to f64. Values just above 2^53 can therefore disagree at the helper level. The intended cross-runtime behavior needs an explicit oracle before a port copies either implementation wholesale. These cases belong in an adjudicated semantic corpus: annotate known baseline disagreements, establish the intended result, then require Vive to preserve that result. Do not silently count shared bugs as parity.

## Language mechanisms justified by this slice

| Mechanism | Concrete pressure from DefraDB | Keep out of the first pilot |
|---|---|---|
| Tagged unions and recursive data | Select, Requestable, scan shapes, bounds, option values, JSON trees | A universal boxed object runtime |
| Nominal domains | Field/index/worker IDs, row counts, byte offsets, cap values, normalized numeric kinds | Automatic conversion between IDs sharing the same integer representation |
| Immutable spans and query regions | Borrow schema/filter input once and release it with the planning call | A mandatory tracing GC or global ARC |
| Exhaustive pattern checking | A new scan/value variant must force updates to encoders and planners | Silent catch-all conversion to an unrelated default variant |
| Explicit effects at interfaces | The selector is pure; probes read a snapshot; authorization can call remote providers | Embedding network/storage calls inside a purportedly pure optimizer |
| Owned move plus temporary read view | Pass-through nodes can move a row; sort/group/permission queues retain it | A language-wide claim that every row operation is zero-copy |
| Awaited resource completion | Scan and Lens close can perform work; ordinary memory drop is insufficient | A hidden async destructor or second bundled executor |
| Native ABI generation | Caller-owned flat records and sum tags give a testable Rust/C boundary | Foreign Rust layouts or transmuted vtables |
| Shared generic implementation | Dynamic collection schemas should reuse operator code | One monomorphized pipeline per runtime schema |

`limit: 0` means unlimited in the query language and is normalized before creating the final LimitNode (`planner/builder/groupby.rs:318-330,376-388`). An internal `Unlimited | AtMost(NonzeroCount)` is clearer than propagating this sentinel through all operators. For probes, preserve the original numeric reply and requested work cap, with an interpretation such as `CountedEntries(n) | CappedOrUnfinished(reported, cap) | Unavailable`. `cap` is not a cardinality lower bound: the storage estimator returns it for unfinished or unsupported scans, and empty IN/OR branch probes consume the shared work budget too (`db/src/read/index_count.rs:12-25,104-129`). [R31] The reported quantity concerns index-entry work, not necessarily distinct matching documents.

Runtime query depth also needs a resource policy separate from source-language type depth. The default GraphQL depth is 20 and filter depth 50 (`limits.rs:3-10`), while nested join construction checks its own zero-indexed maximum depth 10 (`planner/builder/mod.rs:35-39`, `planner/joins/mod.rs:65-71`). A port should preserve externally accepted/rejected shapes deliberately, and may use an explicit traversal stack to avoid conflating data depth with the native call stack.

These are requirements for expressive APIs and safe implementation, not a demand to put database algebra into the core language. Relational ordering, authorization state and cardinality laws belong in a library/IR with constructors that establish its invariants. Keep phantom tags representation-erased when possible so stronger contracts do not imply more retained machine code.

## Concrete first-port boundary

This is a proposed interface, not implemented Vive syntax:

```
plan_index(borrow RequestView, borrow CatalogView, borrow ProbeFacts)
    -> Result<ScanChoice, PlanningError>

ScanChoice = FullScan(reason, residual)
           | IndexScan(index_id, shape, order, residual, fetch_bound)

shape = Exact(values) | Prefix(values) | Range(prefix, lower, upper)
      | Membership(values, suffix) | Union(branches)

probe_step(own ProbeState, ProbeOutcome)
    -> AskProbe(index_id, scan_descriptor, cap, next_state)
     | Finished(EstimateFacts)
```

Input views are flat immutable spans with nominal FieldId/IndexId/ExprId/ValueId and a typed literal pool. They borrow Rust-owned memory for this call. Avoid passing Rust `Vec`, `String`, `Arc`, trait objects, `Future`, or closure layouts across C. Output is a tagged descriptor in caller-owned storage, or a result arena with one explicit owner and release operation. The first port should prefer caller-owned storage so allocator provenance stays simple. No Rust object is fabricated from Vive bytes.

The host already validates the request and gathers schema/index liveness under the correct snapshot. Rust resolves every `AskProbe` asynchronously; Vive owns the decision state and cap progression. Encode unavailable information distinctly from zero matches. Preserve the existing `Option<u64>` numeric transport and the requested cap; a reply equal to the cap must be treated as capped/unfinished rather than as a cardinality bound. `count_index_scan` can return the cap after unsupported work or after many empty branch probes consume its shared budget. Do not substitute a new cardinality interpretation into the controller while porting it. Bind estimates to the collection plus exact filter used, matching `SelectEstimates::for_select`; skip estimate-driven reselection for cursor requests because a cursor's key belongs to its selected index. [R6], [R29]

The result names a residual predicate from the input expression arena and states whether the scan truly preserves requested order. Preserve predicate nodes that the port does not yet interpret as explicit host-owned nodes; do not silently drop them. For the complete selector phase, the flat view must retain the original logical expression structure, array quantifier, JSON path, null/missing distinctions and schema kind; a pre-scored candidate table is insufficient. Rust then constructs its existing nodes, applies security and output operations, and produces responses. Validate foreign pointer/length/tag consistency once when constructing the safe wrapper. Test semantic equivalence offline against the native Rust implementation rather than adding repeated comparison work to production queries. Do not add a row-by-row foreign validation layer as the price of every query.

### Minimum language slice before the first substantive port

The pure selector needs monomorphic records and tagged unions, read-only typed spans, UTF-8/string comparison or interned IDs, loops and indexing with defined failure, explicit results, and generated C-layout/Rust adapters. Caller-supplied output storage avoids making a general allocator or collection library a prerequisite. Nested input data can be represented in one immutable arena with integer references; temporary candidate collections can use caller scratch space or a small explicit region.

It does **not** need general async functions, a Vive task scheduler, a garbage collector, traits matching Rust's trait-object ABI, higher-rank generics, a database-specific query DSL, or a full LSM engine. Those capabilities should not delay the pilot. Conversely, merely wrapping an integer ranker with the current numeric frontend would not demonstrate that the language can represent the actual planner data and invariants.

For the probe controller, Rust owns the immutable request, schema snapshot, and controller state for the whole drive. Each synchronous step borrows them; any reference retained in state is an index/handle whose owner remains explicit. The controller returns before Rust awaits I/O. This allows a useful asynchronous *application* without a foreign asynchronous *calling convention*.

## Migration phases and exit evidence

| Phase | Work | Evidence required |
|---|---|---|
| 0 | A Rust-called synchronous Vive function selecting among small candidate records | ABI correctness on empty/nonempty spans, output capacity, tags, errors and both directions. This is interop evidence only. |
| 1 | Pure eligibility, bounds, ordering and residual planning | Differential descriptor corpus over the real Rust helpers; independent end-to-end query results through unchanged Rust executor. |
| 2 | Probe-step controller | Same sequence of index/cap requests and final decisions under scripted completed/capped-or-unfinished/unavailable/error results; no storage transaction or borrow crosses a foreign suspension. |
| 3 | One leaf/pass-through operator | Host executor bridge, owned/lending row rules, early termination, failure/close/cancellation behavior, actual row and allocation counts. |
| 4 | Joins/aggregates/executor | Full semantic corpus, independent Go compatibility, security and snapshot consistency, canonical values and cursor behavior, resource cleanup. |
| 5 | Worker scheduling mechanisms | Only after a demonstrated need: request-affinity admission, cancellation, fairness and local futures, with the existing runtime kept as control. |

The operator port should not proceed because the pure planner compiles. It proceeds when Vive supports containers/ADTs, lifetime-preserving host handles, checked foreign calls, errors and cleanup protocols with a usable toolchain.

## Validation corpus for the planner slice

Use current repository tests as seed material, not the only oracle: `query/src/planner/index_selection/tests.rs`, `estimate_tests.rs`, `planner/builder/tests.rs`, `query/tests/go_behavioral_compatibility_tests.rs`, and integration areas `query/index_fallback_4633`, `planner_4656`, `planner_4684`, plus `cursor`. [R30]

Required cases include:

- No indexes; unusable first field; gapped composite prefix; 12+ covered fields; equal-score candidate permutations; unavailable versus zero counts; a selective range defeating broad equality; partial estimate maps reverting to shape.
- Schema-sensitive literals: Float32 rounding, large integer/float boundaries, DateTime versus identical-looking String, empty/null/missing JSON and nested JSON paths.
- `_any`, `_all`, `_none`, membership, duplicate OR hits, composite membership suffixes, inclusive/exclusive/unbounded ranges, reverse scans, mixed directions, equality-fixed leading columns.
- Empty/absent doc restrictions; exact document ID with a broad scope-field index; deleted rows requiring full scan; invisible rows before limit/offset; authorization failure behavior; predicate type errors that an index might otherwise hide.
- First and subsequent cursor pages, forward/backward/no token, null keys, nonunique ties, schema/index changes, attempted use of seek bytes with the wrong index.
- Joined predicates for relations not in output; aliases before/after aggregation; selected child limit versus aggregate over all children; hidden ordering fields removed from output.
- Normal, empty, failed and cancelled executions; end-to-end result rows and ordering independent of EXPLAIN rendering.

Do not compare only plan JSON. Compare public query data/errors/order, chosen index and bounds, residual behavior, actual probe/scan counts, and resource completion. Run both Rust-only and mixed Rust/Vive paths against the same snapshot. Preserve both the initial descriptor and final effective execution parameters: the native builder can remove a previously proposed limit/offset when it attaches a residual predicate. Record native fallback coverage for every excluded shape, so fallback success does not masquerade as a completed port. Benchmarks should separately report input projection, FFI calls, Vive planning, descriptor-to-Rust construction, probes, execution, allocations, and complete deployment bytes. Initial hypothesis: the port primarily validates language design; a speedup is unmeasured and not guaranteed.

## Later execution addendum: five focused defects confirmed

After this source audit, the validation agent downloaded the prebuilt CI integration binary for the exact inspected commit and ran isolated local nodes. All five selected cases reproduced. The complete setup, exact requests, raw evidence references, before/after controls and lifecycle are in [semantic-probes.md](semantic-probes.md).

| Case | Observed result |
|---|---|
| Twelve covered composite-index fields | Eleven-field query succeeds; twelfth field produces HTTP 500 and subtraction-overflow panic at `conditions.rs:399`. The worker catches it and the node continues serving. |
| Empty-array `_all` | Before creating the index, both empty and `[101]` rows match `_all > 100`; after index creation only `[101]` matches, while the empty row remains stored. |
| Integer ordering above 2^53 | Stored integers 9007199254740992 and 9007199254740993 remain distinct; `> 9007199254740992` returns no rows because the residual comparator loses precision. |
| Timestamp-shaped String | Offset-different text denoting the same instant matches before indexing and disappears after indexing; the original text still resolves through the index. |
| Order-only index with ACP and limit | An anonymous user initially gets the public row; after creating a name-ordering index, `limit:1` returns an empty list because the first indexed row is private. Unlimited anonymous and owner controls retain their expected rows. |

Provenance: CI run 40167502467, artifact `defra-ci-binaries`/12588654493; `cargo build -p cli --profile super-dev`; the binary reports commit `76e33a06a85d4e5108a59f2aac92070df70e51de`, Rust 1.98 Linux/x86_64 and Go compatibility `53f0e76a3`. The nodes used a memory store, no P2P, no keyring and one worker; the ACP case added local document ACP. They were stopped after testing. These are focused exact-head **super-dev** observations, not release-performance data, a complete compatibility suite, or live Go-node validation. No source fixes were made.

## Source references

Each link is pinned to the inspected Rust commit.

- **R1** [crates/query/src/planner/traits.rs:18-53](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/traits.rs#L18-L53)
- **R2** [crates/query/src/planner/builder/mod.rs:287-788](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/mod.rs#L287-L788)
- **R3** [crates/query/src/pooled/mod.rs:1-79](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/pooled/mod.rs#L1-L79)
- **R4** [crates/query/src/pooled/route.rs:1-97](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/pooled/route.rs#L1-L97)
- **R5** [crates/query/src/plan/permission_filter.rs:22-26](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/permission_filter.rs#L22-L26)
- **R6** [crates/query/src/planner/index_selection/estimate.rs:19-95](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L19-L95)
- **R7** [crates/query/src/plan/select.rs:139-197](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/select.rs#L139-L197)
- **R8** [crates/query/src/runner/query/mod.rs:110-136](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/query/mod.rs#L110-L136)
- **R9** [crates/query/src/runner/executor.rs:297-363](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/executor.rs#L297-L363)
- **R10** [crates/query/src/mapper/types.rs:449-494](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/types.rs#L449-L494)
- **R11** [crates/query/src/runner/turn.rs:1-10](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/turn.rs#L1-L10)
- **R12** [crates/query/src/runner/query/select.rs:20-353](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/query/select.rs#L20-L353)
- **R13** [crates/query/src/runner/query/simple.rs:28-163](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/query/simple.rs#L28-L163)
- **R14** [crates/query/src/runner/query/nested.rs:35-190](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/query/nested.rs#L35-L190)
- **R15** [crates/query/src/planner/builder/filter_prep.rs:25-171](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/filter_prep.rs#L25-L171)
- **R16** [crates/query/src/planner/index_selection/types.rs:11-174](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/types.rs#L11-L174)
- **R17** [crates/query/src/doc.rs:13-28](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/doc.rs#L13-L28)
- **R18** [crates/query/src/planner/index_selection/values.rs:24-55](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/values.rs#L24-L55)
- **R19** [crates/query/src/mapper/filter/eval/operators.rs:9-119](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L9-L119)
- **R20** [crates/query/src/planner/index_selection/conditions.rs:13-88](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L13-L88)
- **R21** [crates/query/src/planner/index_selection/conditions.rs:220-380](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L220-L380)
- **R22** [crates/query/src/plan/index_scan.rs:86-96](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/index_scan.rs#L86-L96)
- **R23** [crates/query/src/runner/fetcher.rs:14-86](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/fetcher.rs#L14-L86)
- **R24** [crates/query/src/doc_stream.rs:8-38](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/doc_stream.rs#L8-L38)
- **R25** [crates/query/src/runner/plan_drive.rs:8-28](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/plan_drive.rs#L8-L28)
- **R26** [crates/workers/src/pool/deadline.rs:104-129](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/deadline.rs#L104-L129)
- **R27** [crates/query/src/plan/limit.rs:70-105](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/limit.rs#L70-L105)
- **R28** [crates/query/src/planner/index_selection/conditions.rs:383-443](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L383-L443)
- **R29** [crates/query/src/planner/index_selection/estimate.rs:98-139](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L98-L139)
- **R30** [crates/query/src/planner/index_selection/tests.rs:613-668](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/tests.rs#L613-L668)

- **R31** [crates/db/src/read/index_count.rs:12-129](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/read/index_count.rs#L12-L129)

Additional source locations: schema index public construction `crates/schema/src/index.rs:24-32,143-149`; SDL index includes `crates/query/src/sdl_parse/builder.rs:575-615`; collection validation `crates/schema/src/collection.rs:361-371`; index creation validation `crates/db/src/index/manager/mod.rs:336-351`; checked release profile `Cargo.toml:230-235`; permission execution `crates/query/src/plan/permission_filter.rs:292-350`; full order materialization `crates/query/src/plan/orderby.rs:298-329`; grouping materialization `crates/query/src/plan/groupby/plan_node.rs:24-66`; GraphQL parser owned output variants `crates/query/src/query_parse/parser.rs:56-86,419-470`.

[R1]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/traits.rs#L18-L53
[R2]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/mod.rs#L287-L788
[R3]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/pooled/mod.rs#L1-L79
[R4]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/pooled/route.rs#L1-L97
[R5]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/permission_filter.rs#L22-L26
[R6]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L19-L95
[R7]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/select.rs#L139-L197
[R8]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/query/mod.rs#L110-L136
[R9]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/executor.rs#L297-L363
[R10]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/types.rs#L449-L494
[R11]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/turn.rs#L1-L10
[R12]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/query/select.rs#L20-L353
[R13]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/query/simple.rs#L28-L163
[R14]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/query/nested.rs#L35-L190
[R15]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/filter_prep.rs#L25-L171
[R16]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/types.rs#L11-L174
[R17]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/doc.rs#L13-L28
[R18]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/values.rs#L24-L55
[R19]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L9-L119
[R20]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L13-L88
[R21]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L220-L380
[R22]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/index_scan.rs#L86-L96
[R23]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/fetcher.rs#L14-L86
[R24]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/doc_stream.rs#L8-L38
[R25]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/runner/plan_drive.rs#L8-L28
[R26]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/pool/deadline.rs#L104-L129
[R27]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/limit.rs#L70-L105
[R28]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L383-L443
[R29]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L98-L139
[R30]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/tests.rs#L613-L668

[R31]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/read/index_count.rs#L12-L129
