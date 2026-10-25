# Go DefraDB query planning: evidence for Vive design

Source audit on 2026-10-25. Go baseline: `sourcenetwork/defradb@a19570c8200a4e4d98fb572183157e828379cb98`. The baseline checkout was unchanged. A later [six-case helper probe](go-helper-probes.md) ran the real `internal/connor` package through a Go test overlay with Go 1.27.0; no Go database, full test suite, or benchmark was executed. Statements below distinguish observed implementation from proposed design. Other test citations show checked-in intended behavior, not a fresh passing run.

## Decisions this evidence supports

1. **Port a pure planner subproblem before the execution engine.** The Go planner is coupled to transaction/catalog access, identity, Lens migrations, P2P searchable-encryption operations, and mutable execution nodes. A foreign call that takes a frozen catalog, structurally translated filter, ordering, and probe observations is a tractable first boundary; crossing the ABI for each iterator operation is not.
2. **Do not translate the name `parallelNode` into parallel execution.** Its implementation calls children in serial loops. Child scans share counted cursor state, and some nodes depend on the DocID supplied by earlier children. The package has potential parallelism, not a working general parallel query scheduler.
3. **Keep the query/data model dynamic without making the implementation untyped.** Queries and schemas are runtime input. Closed operator/value variants, interned identifiers, checked field handles, and arena-owned graphs are more useful than a new monomorphized program for every schema.
4. **Separate plan description, opened resources, and mutable execution state.** Go's same object holds configuration, rewiring state, counters, current rows, and storage resources. Its existing cleanup regressions and back-references are concrete evidence for resource protocols and explicit ownership in Vive.
5. **Define legal rewrites from database semantics, not textbook relational algebra alone.** Migrations, missing fields, relation filtering, authorization, hidden grouping rows, index readiness/epochs, and observable result order all constrain transformations.

## 1. End-to-end request path

### Parsing and transaction entry

`DB.ExecRequest` inserts an optional identity, resolves the operation name/variables, parses the request, then obtains a transaction. It discards the transaction on exit and commits only if execution returned no GraphQL errors. Truncate is a distinct path: it must be standalone, cannot run inside an existing transaction, and owns collection locking outside this ordinary transaction. This is already more than a generic function returning JSON. [G1]

`BuildRequestAST` delegates syntax to `graphql-go`. `Parse` chooses a schema manager for the active transaction when one exists, validates similarity arguments and the GraphQL document, and converts the validated AST into Defra's request representation. Schema publication has commit/discard callbacks. A reusable plan is therefore relative to a catalog/schema state, not merely the request text. [G2]

`ParseRequest` uses `BuildExecutionContext` to select an operation and expand variables. `CollectFields` returns a map, so a separate traversal reconstructs first-encounter response-key order. This traversal expands fragment spreads at their use position; a fragment's definition location is not its execution position. It also accounts for skipped/included fields. The parser normally emits the selected operation, so `MakePlan` choosing the first parsed query/mutation is not by itself evidence of an operation-selection defect. [G3]

### Mapping

`mapper.ToOperation` assigns contiguous selection indices in input order, creates a `DocumentMapping`, and partitions selections into ordinary selects, commit selects, and mutations while retaining those indices. `toSelect` resolves collections/schema metadata, creates the mapped fields, then resolves filter dependencies **before** aggregate conversion, missing order dependencies, underlying aggregates, secondary relation IDs, and group dependencies. Columns not requested for output can still be necessary to execute a filter/order/join. [G4]

This supports a language distinction between **result shape** and **working row shape**. Eliminating a field because it is not rendered can break a query. A field identifier should be checked against its mapping once, then support efficient access; runtime string lookup and unchecked `any` downcasts need not be the whole interior API.

### Plan construction and rewrites

`MakePlan` maps the operation, constructs its node tree, and calls `optimizePlan`; the latter performs recursive expansion and wiring. There is no clean logical-plan → physical-plan boundary in this code. `selectTopNode` initially holds a select plus pending group/order/limit/aggregate parts; `planNode` becomes its wired execution root. Expansion traverses children, wires similarity first, grouping next, dependent aggregates in reverse order, ordering unless an index provides it, and finally limits. Orphan-join rewiring is deferred until the full chain exists. [G5]

For an ordinary query such as:

```graphql
query {
  User(filter: {age: {_gt: 18}}, order: {name: ASC}, limit: 10, offset: 5) {
    name
  }
}
```

an illustrative plan, **when an age index is selected and cannot satisfy name ordering**, is:

```text
operation
  selectTop
    limit/offset
      stable materializing order
        select (remaining relation/post-migration predicates)
          scan
            index or prefix fetcher
            permission filter
            local predicate filter
```

This is a source-derived example, not a captured runtime EXPLAIN. `age` must be available internally even though only `name` is rendered. Index choice, history queries, views, migrations, relations, and vector search can change the chain. [G4–G8]

### Opening, driving, closing

The internal `planNode` protocol is `Init`, `Start`, `Prefixes`, `Next`, `Value`, `Source`, `Kind`, `DocumentMap`, and `Close`. `Next` cannot be called after a terminal false; `Value` is meaningful only after `Next`; only `Kind` and `Source` are safe after `Close`. These are implicit typestate rules with real resource consequences. [G9]

`RunRequest` makes the plan, defers closure, initializes it, dispatches EXPLAIN requests, then drives `Start`/`Next`. The driver renders each document using the mapping. `operationNode.Next` collects each child selection into a complete slice; the outer driver also collects result maps. A streaming leaf is therefore not proof of a bounded-memory query API. [G10]

## 2. What “scheduler” means here

The package documentation calls the plan a Volcano iterator graph with potential parallelism. The executable implementation is synchronous pull evaluation. A source search of `internal/planner` found no goroutine/channel/WaitGroup/errgroup-based query driver. This is a scoped observation about this package, not a claim that DefraDB as a whole is single-threaded. [G9, G11]

`parallelNode` is especially instructive:

- Lifecycle operations iterate over children serially and join errors.
- `Init` moves `dagScanNode` children after row-producing children because they need the DocID supplied by `nextMerge`.
- `Next` visits children in a `for` loop and merges their fields into one current row.
- `nextAppend` supplies the current DocID through the generic `Prefixes` API, reinitializes a child, and collects its results.
- Multi-join wiring can replace a shared source with `multiScanNode`, which invokes the source only once per declared reader cycle. Its `Init`, `Start`, `Next`, and `Close` each have separate counting state. [G11–G12]

This is fan-out coordination, not arbitrary concurrent execution. A naive port that spawns one task per child would change source advancement, field merge order, and write multiplicity. A comment on shared-source wiring explicitly says repeated reads of a mutation must not trigger repeated mutations. [G11]

At the operation root, selection order is semantic. The checked-in regression test describes randomized mutation order caused by collecting operations in a Go map. It verifies request-order creation and subsequent insertion-order query results; a second test covers a fragment spread before an inline mutation despite the fragment's later definition location. Vive should preserve ordered sequences and explicit dependency edges rather than reintroduce map-order dependence. [G13]

### Consequences for a future Vive scheduler

Represent at least three distinct graphs:

1. An immutable logical/physical plan describing operators and dependencies.
2. Resource ownership: transaction, cursor, borrowed buffers, and external callbacks.
3. A runtime schedule of opened operator instances, each with its own mutable state.

Only the third graph belongs to an executor. A candidate scheduler may run independent CPU work concurrently, but a mutable cursor, ordered mutation sequence, or shared row assembly requires explicit sequencing/fan-out. Read-only does not automatically mean independently executable: two read operators can share one cursor or one mutable result buffer.

Initially retain Rust's executor, storage, and cancellation machinery. Porting index selection or filter analysis exercises real language requirements while avoiding a new async runtime as a prerequisite.

## 3. Optimizer rules that need explicit semantics

### Indexes: eligibility is not estimated cost

Go's `selectIndex` uses the fixed priority Filter → RelationID → Ordering. Filter candidates are sorted by name and the first is picked for determinism. Join inversion similarly takes a qualifying index, with a comment pointing to future cost analysis. This is a heuristic policy, not a cardinality-based optimizer. [G6]

The Rust tree separately contains `select_best_index_with_estimates`; a faithful initial Rust-component port must preserve that implementation's policy, not replace it with Go's simpler heuristic and attribute the difference to Vive. The relevant Rust source is `crates/query/src/planner/index_selection/{conditions,estimate}.rs`; another research memo covers it in detail.

Index availability has a state machine. `QueryableIndexes` excludes indexes with building/failed records. An index fetcher resolves its current epoch through the transaction; a missing epoch is an error rather than silently scanning a different namespace. Thus a planner input should carry a frozen set of eligible indexes and the necessary snapshot/version identity. “Index exists” is insufficient. [G14]

The fetcher also rejects an indexed implementation for an OR across different fields before extracting indexed-field predicates, because otherwise the partial OR would lose rows. A fallback to prefix scan is deliberate. This is a concrete completeness obligation for any predicate extraction or index-coverage analysis. [G15]

### Migrations are transformation barriers

Select construction keeps a filter above Lens when migrations exist, rather than relying only on a pre-migration scan filter. The Lens fetcher suppresses the inner filter when no migrated index is available; when an index has been rebuilt over migrated values it can use that index. It also fetches all fields because a migration may depend on fields not selected by the query. The checked-in test creates ages 20, 30, 25, and 32, installs a migration that adds 5, and requires `age = 30` to return the originally-25 record (Fred); `age = 35` returns the originally-30 record (John). Pushing the predicate indiscriminately below the transform changes results. [G7, G16, G25]

The Lens fetcher additionally calls `updateDataStore` after lazily migrating an old document. That function writes modified fields and the target collection version into the transaction. Thus a GraphQL query can have write effects through lazy migration. Classify operations by their actual capabilities and state transitions, not merely by the word “query.” The ordinary request entry already creates a writable transaction. [G1, G25]

Vive effects need not encode a theorem for every database rewrite. The language should make transformation metadata, value domains, fallible transforms, and explicit barriers expressible, while the planner library owns the domain-specific legality rules.

### Relation predicates and returned child predicates are different

The Go planner documents this example directly: filter parents by whether a device has model `Walkman`, while returning each qualifying parent's devices filtered to `Galaxy`. During join inversion, reapplying the parent relation filter to the already-filtered returned children would incorrectly reject the parent. The implementation extracts the relevant child predicate and, in a specific subfilter case, removes the corresponding parent condition. [G17]

Do not flatten these into one filter. A logical plan should distinguish a relation-existence predicate from the projection of returned related rows. This distinction is needed before cost-based join reordering or common-subexpression elimination.

### Historical queries have a different physical capability set

CID queries use a versioned fetcher backed by a temporary store without current secondary index data; index selection is skipped. A field-block CID can be shared by more than one document, so source construction resolves all owning documents, optionally constrained by explicit DocIDs. A CID that resolves nowhere is an empty scan, not permission to fall back to the entire collection. [G7, G18]

This motivates distinct typed scan specifications—current snapshot, explicit DocIDs, historical CID/owners—rather than overloading one generic byte-prefix slot. The code itself documents that passing a CID through `[]keys.Walkable` is an interface limitation. A port should preserve behavior without preserving that accidental abstraction leak. [G7]

### Missing is not just null

`KeyResult` carries `MissProp`; dynamic JSON property access sets it when a property is absent. `ne` returns false for a missing property, despite nearby comments in other files saying it returns true. `not` instead inverts equality. Consequently `not(eq(x,v)) → ne(x,v)` is not a safe assumed rewrite over arbitrary missing JSON input. This is source-level reasoning, not a newly executed behavioral test. [G19]

The internal value model should distinguish absent field, null value, scalar, list, and object as required by the database semantics. Typed schemas may prove that some states are impossible; the proof does not automatically apply to dynamic JSON or foreign input. Preserve the distinction in the ABI rather than collapsing it through ordinary JSON serialization defaults.

### Hidden rows and result order are observable

`Doc.Hidden` means “do not render,” while the row still travels through the plan. Grouping marks child rows hidden for offsets/limits; aggregate reduction skips them to avoid applying offsets twice. Replacing hidden rows with immediate deletion can change aggregate or join behavior. Stable sort is explicitly used, and equality on sort keys retains prior order. These are testable behavioral contracts, not incidental implementation choices to discard during a translation. [G20]

## 4. Memory, ownership, and lifecycle requirements

### What the row model actually contains

`core.Doc` contains `[]any`, hidden state, status, and collection version identity. `DocumentMapping` stores output render keys, name→multiple-index mappings (aliases/filter variants), and child mappings. `Clone` recursively clones child Docs/Doc slices but otherwise copies the interface value; it does not recursively copy every possible slice/object payload. A language port must define what `clone` means rather than assume the Go helper proves complete deep copying. [G21]

`DocumentContainer.AddDoc` clones rows because consumers may mutate them. `pipeNode` lazily caches rows, then clones cached values on read because consumers may mutate while rendering. This is direct evidence for either owned row values, explicit copy-on-write, or a borrowing API that prevents mutation of shared cached state. Blindly returning borrowed mutable rows would be incorrect. [G22]

The compact implementation candidate is a runtime tagged value plus schema/row descriptors, with owned row buffers and selectively shared immutable payloads. Do not monomorphize the entire query executor for every user schema or query AST. Specialized scalar kernels can remain optional; the heterogeneous database must still be expressible without uncontrolled code growth. This is a proposed design, not measured evidence that one layout wins.

### Cycles do not automatically require tracing GC

Top-level aggregates can use their containing `topLevelNode` as a source. That node has an `isInRecurse` flag to avoid recursive traversal/execution. This is an operational object-graph back-reference, not evidence that the logical query is recursively defined. A plan arena with stable NodeIds, explicit aggregate dependencies, and separate evaluation frames can model the intended behavior without tracing GC or raw cyclic owner pointers. [G23]

### Resource protocols are already regression-sensitive

Checked-in tests require all siblings to close after an earlier sibling's close error, both join sides to close, and a successfully initialized child to close when the later parent initialization fails. `multiScanNode` tests additionally require per-cycle result/error sharing and clearing stale errors. [G24]

The current implementation is not uniformly using that policy. `parallelNode` and `topLevelNode` join close errors; `operationNode.Close` returns on the first child error. Also, `RunRequest`'s deferred closure assigns a local `err`, while the function's return parameters are unnamed, so this assignment does not replace an already computed return result. These are source-audit findings requiring targeted reproduction before reporting user-visible failures. They illustrate why a language-level `defer` alone is not a complete resource/error policy. [G10, G11, G23–G24]

For Vive, define the cleanup protocol explicitly: opened resources are consumed exactly once; partial construction owns its successful subresources; cleanup continues after individual failures; the operation outcome and cleanup outcome have an intentional composition rule; and an async cancellation path runs the same cleanup protocol. Do not attach “must close” to memory reclamation or assume an allocator/RC policy establishes transaction termination.

### Cancellation must cover CPU-only work too

The execution context reaches fetchers through the stored planner context, but `orderNode`'s materialization/sort path and the top-level `executeRequest` loop contain no direct context check. Go runtime preemption is not itself cancellation of a query. The relevant Vive abstraction is an explicit cancellation/budget capability available at bounded work points, including filter walking and sorting—not necessarily an async effect on every scalar operation. No cancellation-latency measurements were run. [G8, G10]

## 5. Proposed initial port boundary

The first usable milestone should operate within the existing Rust database:

```text
Rust parse + schema validation + catalog/statistics snapshot
                    |
                    | one owned/borrowed input boundary per planning request
                    v
Vive pure index/filter analysis
                    |
                    | chosen index / scan bounds / residual predicate / reason
                    v
Rust plan construction + authorization + storage + executor
```

Start with **one** already-cohesive Rust function family, such as index/filter analysis with supplied estimate observations. Vive must interpret the filter and catalog; a helper receiving already eligible, scored candidates is only an ABI smoke test. Require no database callbacks from Vive. Do not begin by serializing the entire Go pointer graph. Do not cross the ABI for every fetched row. A compact C-compatible adapter is a practical first bridge to Rust; direct Rust ABI dependence is a separate toolchain promise.

The input contract needs runtime-tagged filter expressions; stable field/index identities; catalog readiness, ordered fields, uniqueness and field types; requested ordering and limit; optional capped entry-probe observations; and an explicit allocation/work budget. The output needs the selected strategy, residual filter, ordering guarantee, and a structured reason/error. Selection should be deterministic under the same input and tie-break policy. Unavailable observations must remain distinct from measured zero, and a capped or unfinished probe must not become a claimed cardinality lower bound.

Recommended staging:

1. **Extract and freeze inputs in Rust.** Keep the baseline function unchanged and make its tests call both entrypoints.
2. **Port the exact policy.** Compare selected strategy, bounds, residual predicate and ordering guarantees over generated and curated filters. Do not change query semantics or optimizer policy at the same time.
3. **Integrate into real queries.** Use the existing Rust execution engine; compare result values, order, errors, visibility, and cursor behavior. Different legal plans need not have identical EXPLAIN shape unless compatibility tests explicitly require it.
4. **Measure the useful change.** Separate algorithm cost, foreign-call/marshalling cost, planning latency, complete query latency, allocation count, peak memory, and linked application bytes. A microkernel size improvement is insufficient.
5. **Only then grow the boundary.** Add broader dependency extraction and physical-plan representation. An executor/runtime-scheduler port follows only after ownership and cancellation protocols are implemented and exercised; the smaller probe-policy scheduler below can move earlier.

## 6. Minimum regression corpus for the planner slice

These are proposed acceptance cases based on observed code and checked-in tests. The later team probes described in Section 7 exercised a small subset; this corpus as a whole has not been run in this audit.

| Family | Failure the case must catch |
|---|---|
| Multiple mutations and fragment spread ordering | Replacing ordered selections with map iteration or concurrent execution |
| Same parent filter and different returned-child filter | Conflating relation existence with child projection |
| Migration changes a filtered value | Illegal predicate pushdown through Lens |
| OR over indexed and unindexed fields | Partial index predicate losing rows |
| Index building, failed, ready, rebuilt epoch | Planning against incomplete/wrong index contents |
| Missing JSON field versus explicit null | Unsound boolean simplification or foreign-value collapse |
| Aliased fields and unselected order/group fields | Losing internal dependencies when pruning outputs |
| Stable equal-key sort plus limit/offset | Changes in deterministic visible result order |
| CID shared by multiple documents | Treating content identity as unique document identity |
| CID lookup with no owner | Incorrect full-scan fallback |
| Group child limits followed by aggregate | Applying limits twice or dropping hidden bookkeeping rows |
| Shared scan feeding multiple joins/mutations | Double advancement or double write |
| Init failure after one cursor opens | Resource leak on partial construction |
| Multiple close failures | Skipping cleanup or losing operation/cleanup failure information |
| Long no-match scan, deep filter, large sort | Unbounded work between cancellation/budget checkpoints |

## 7. Adversarial follow-up: cleanup and the first seam

### Cleanup control flow: what is certain and what is unrun

The following source conclusions have different scopes:

| Finding | Exact evidence | Certainty and limit |
|---|---|---|
| Driver loses close errors | `RunRequest` returns `(map[string]any, error)` with unnamed results; deferred closure only assigns its local `err` | Static Go control flow establishes that this assignment cannot modify a return result already evaluated; no live database failure was injected |
| Some composite close paths stop early | `operationNode.Close`, `groupNode.Close`, `dataSource.Close` return immediately on a child's error | Later calls are visibly skipped in these methods; a real resource leak depends on a failing close and an acquired later resource |
| Other composites attempt all closes | `parallelNode.applyToPlans`, `topLevelNode.Close`, `invertibleTypeJoin.Close`, `orphanPointLookupNode.Close` call all children and join errors | This is the intended policy represented by existing regression tests |
| Sequence attempts all, reports first | `sequenceNode.Close` records first error but keeps calling later children | Resource visitation and error aggregation are separate policies |
| Partial-init cleanup can meet outer cleanup | `invertibleTypeJoin.Init` closes the child if parent initialization fails; outer `RunRequest` still defers closure of the whole plan | A child can be closed once by rollback and again by outer traversal. Harm depends on idempotency of the underlying resource; the public node comment does not promise idempotent `Close` |

For the first finding, a successful path computes the return tuple `(res[0], nil)` at `planner.go:876-878`, then runs deferred `Close`; setting a local variable afterward cannot replace the tuple's error slot. Failure paths likewise compute `(nil, err)` first. The EXPLAIN return also evaluates its callee's tuple before the deferred callback. This is not merely “close errors may be ignored”; the driver's attempted reassignment cannot expose them through these returns. [G10]

The existing `close_propagation_test.go` covers: all children of parallel close; all children plus both error messages of top-level close; both sides of invertible join; child rollback after parent `Init`/`Start` failure; multiScan close outcome independent of an old init error; clearing per-cycle errors; and one shared underlying advance per reader cycle. A repository search found no driver-close-error test or equivalent operation/group/dataSource close-failure test. No tests were executed. [G24]

There is a second protocol ambiguity: `Next() (bool, error)` permits both a row and an error. The multiScan test explicitly constructs `(true, transient_error)` and calls it contract-valid. Yet `selectNode.Next`, `limitNode.Next`, and `parallelNode.nextMerge` only propagate the child error when the boolean is false; the outer driver and sorting node check any error first. A port needs an explicit semantic decision here. `Result<Option<Row>>` rules out simultaneous row/error; if the application truly needs a yielded row with a warning or a retryable event, use a named stream variant instead of a free boolean/error product. This is a source-level propagation inconsistency, not a reproduced query failure. [G28]

A useful Vive representation owns resources independently of traversal shape: one execution owner contains the cursor/transaction resource table; plan nodes use handles/borrows rather than each recursively “owning” the same upstream cursor. That supports exactly-once finalization even when the plan is a DAG. Resource ownership alone still does not define what an OS/database close failure means. The runtime must choose whether a close attempt retires the handle, how multiple errors compose, and how the original query error remains available. These are proposed design requirements, not an assertion that every resource API can retry a close safely. [G26]

### The minimum selector kernel is not the planner

The first-seam recommendation needs a precise boundary. If Rust prepares a list of `(eligible, score, estimated_count)` tuples and Vive only returns the best tuple, all predicate semantics, type normalization, bounds, and ordering decisions remain in Rust. That is an **ABI/numeric smoke test**, useful for bootstrapping but not evidence of a planner port.

At the audited Rust commit `76e33a06a85d4e5108a59f2aac92070df70e51de`:

- `select_best_index_with_estimates` uses entry counts only when **every usable index** has a count; otherwise it falls back to shape scoring for the whole choice. Complete ties preserve the first input index. It does not alphabetically sort names. Shape scoring includes composite-prefix field coverage, Eq/In/range bonuses and uniqueness. [R1]
- Eligibility and extraction interpret AND, field operators, array `_any`/`_all`/`_none`, JSON paths, and scalar values. OR is handled through a separate complete-branch conversion. [R1–R3]
- `filter_to_index_scan` checks semantic fallbacks, normalizes values according to field types, chooses Exact/Prefix/Range/IN/OR forms, swaps bounds for descending encodings, and forwards limit/offset only when index ordering permits. [R2]
- Value conversion distinguishes a date-looking String from a DateTime using the declared field kind, and Float32 index values from Float64 literals. JSON-path bounds carry PathMin/PathMax sentinels; top-level JSON null has a special representation. [R4]
- The surrounding builder can replace the rank winner with an extended prefix-compatible index that provides a longer useful ordering prefix. It then tries OR conversion and ordering-only fallback. Therefore even the selector's returned index is not necessarily the final access path. [R5]
- The builder attaches scalar residual predicates to `IndexScanNode`. Its `with_residual_filter` method explicitly clears scan-level limit and offset, because candidates must not be counted as rows that passed the predicate. A correct native index choice with an incorrectly retained early limit still loses valid rows. Compare the final executable descriptor after host wiring, not only the pure helper's return value. [R8]

The first **substantive** port should include a cohesive pure access-path library: field-condition interpretation, eligibility/fallback, shape/count selection, scan-parameter construction, and ordering guarantees. Rust can retain GraphQL syntax parsing, schema validation, a frozen catalog, actual statistics I/O, and node construction. The ABI must convey semantic inputs without already computing all access-path outputs. A typed AST is reasonable; a scored-candidate list is deliberately the smaller smoke test.

Returning an input index ordinal is simpler than returning the Rust function's borrowed `&IndexDescription` across a foreign ABI. Preserve candidate-array order: sorting it for “canonicalization” changes ties. Keep unavailable estimates distinct from zero. Preserve the exact filter/collection association, and do not reuse select estimates on cursor pages. [R1, R6]

### A real scheduler-shaped slice without a cross-language Future ABI

The Rust adaptive probe controller is another useful early component. `estimate_filter_indexes` creates viable scans, tries the shape winner first, probes with cap 32, shrinks the cap to the best returned count plus one, and retries with cap 1024 only if no exact count emerged. Any unavailable probe discards the partial estimates. `estimate_select` skips cursor pages, deleted-document queries, and direct point-DocID paths; cursor exclusion prevents a page from switching to an index incompatible with its seek key. [R6]

This can be expressed as a pure state machine:

```text
start(candidates, shape_order) -> state + Probe(index, cap)
advance(state, CompleteEntryCount(n) | CappedOrUnfinished(cap) | Unavailable | Failed(error))
    -> state + Probe(next_index, next_cap)
    | Done(estimates or no_estimates)
    | Failed(error)
```

Rust performs the existing asynchronous storage read and sends its outcome to Vive. Vive owns probe ordering, cap arithmetic, phase transition, and fallback policy. That exercises resumable state, explicit variants, deterministic decisions, bounded work, and Rust interoperability without exchanging Rust `Future` objects. It is a **planning-probe scheduler**, not the database's general query/runtime scheduler.

Checked-in Rust tests verify a selective candidate avoids exhausting a broad shape winner, capped estimates choose the same winner as a reference across boundary sizes, unavailable counts discard partial probes in either phase, and a single candidate performs no estimates. Preserve these behaviors as the baseline. No current speedup has been measured. [R7]

### Concrete probe-controller transition specification

This is a proposed pure-state representation of the **existing policy**, not a policy improvement or implemented Vive program. The host adapter must preserve the fetcher's distinction between a completed entry count, a capped or unfinished probe, unavailable estimates, and an execution error.

State fields are `phase`, ordered scan descriptors, `next_candidate`, current `cap`, a map of this phase's counts, and `saw_exact_count`. A count returned at the requested cap means **capped or unfinished**, not a cardinality lower bound. The real counting implementation budgets empty IN/OR probes as work and reports the cap for unsupported scans, even when fewer than cap entries matched. Completed counts refer to index-entry visits, not necessarily distinct documents or final predicate matches; value filters, limit, offset, and cursor are excluded. [R10]

| State/input | Transition/output |
|---|---|
| Entry with no filter, deleted-document query, cursor parameters, or a direct point-DocID plan | Return no estimates; retain ordinary access-path policy |
| Fetcher lacks index-query support, or indexes do not match current documents | Return no estimates; a host check error propagates as an error |
| Build candidate scans with `filter_to_index_scan`; fewer than two are viable | Return no estimates without any count request |
| At least two candidates | Find the shape winner among candidates and **swap** it with position zero, exactly as the existing code does; initialize phase 1 with cap 32, empty counts, no exact count |
| Need candidate `i` | Emit `Probe(index_i, cap)`; Rust awaits existing `estimate_index_scan` |
| Probe returns count `n` under the requested cap | Store that count; set `saw_exact_count |= n < cap`; set `cap = min(cap, saturating_add(n, 1))`; advance to the next candidate |
| Probe unavailable (`None` today) | Discard this phase's entire counts map and return no estimates; do not choose from the successful subset |
| Probe errors (`Err` today) | Return that error; unavailable and failure are different outcomes |
| Phase 1 completes and any count was exact | Return this phase's counts |
| Phase 1 completes with every probe capped or unfinished | Reset counts/cap/index/exact flag, preserve candidate order, start phase 2 with cap 1024 |
| Phase 2 completes | Return phase 2 counts; the selector breaks saturated ties by shape and then original candidate order |

The source uses `scans.swap(0, position)`, so a compatibility port must preserve that swap rather than a stable “move-to-front.” With three or more candidates that changes the remaining order. The counting loop updates `saw_exact_count` against the **old requested cap**, before shrinking the next request. [R6]

**Concrete checked-in fixture: 5,000 versus 1.** The collection has a composite `scope` index on `(node, session, sequence)` and a `key` index. The filter fixes `node`, `session`, and `key`, so shape scoring prefers the two-covered-field `scope` index. Phase 1 probes `scope` with cap 32, gets clipped count 32, and leaves the next cap at 32. It probes `key` with cap 32 and gets exact count 1. Now there is an exact count, so the controller returns `{scope:32, key:1}` without phase 2. The selector chooses `key`; total counted entries are **33**, as asserted by `small_candidate_avoids_a_full_probe_of_the_shape_winner`. This is a checked-in expected result, not a fresh measured run. [R7]

**Unknown-count example.** If `scope` returns 32 and `key` returns unavailable, the controller returns no estimates rather than `{scope:32}`. The tests inject unavailable outcomes at all four potential probe positions (two candidates × two phases) and require an empty result. A language representation with `Count = integer` plus a sentinel zero would erase this distinction. Use explicit variants at the adapter boundary, while retaining the same baseline outcome. [R7]

**Cursor exclusion is a correctness property.** Cursor seek bytes belong to the index selected for the cursor. The existing `estimate_select` refuses to estimate cursor pages, and `SelectEstimates.for_select` additionally requires no cursor plus the same collection name and filter. Moving this policy into Vive must not let a later page choose a new, more selective index for old seek bytes. That requirement is stronger than a generic “pick cheapest index” function. [R6]

### Cross-runtime comparator disagreement is a design input

The two implementations are not interchangeable mathematical oracles at every helper boundary. These examples require an explicit semantic decision; they have different levels of execution evidence:

| Input pair | Go helper behavior | Rust helper behavior | Design consequence |
|---|---|---|---|
| Two integers `9007199254740993` and `9007199254740992` under greater-than | `gt` uses direct int64 comparison: first is greater | `compare` converts both to f64, where these round to the same value | Preserve integer domains through comparison; conversion to approximate representation must be explicit |
| Integer `9007199254740993` and float `9007199254740992.0` under equality | `numbers.Equal` uses an integer roundtrip check, so unequal | `values_equal` reaches f64 comparison and regards the rounded values as equal | Mixed numeric equality needs an intentional database contract; do not inherit the host's convenient conversion |
| Different strings representing the same RFC3339 instant, e.g. `2026-10-25T00:00:00Z` and `2026-10-24T17:00:00-07:00` | String equality compares strings directly | `values_equal` attempts datetime equality after string inequality | A schema String is not a DateTime merely because the bytes look like one |

Go's exact int64 branch, string equality, and mixed numeric equality were all confirmed by a [focused real-package helper probe](go-helper-probes.md). The same probe confirmed `_all {_gt:100}` returns true for an empty int64 array and `[101]`, false for `[0]`. It is **not** an end-to-end HTTP/GraphQL parity test: parser coercion, schema normalization, and execution-path selection still need to be controlled. [G27, R9]

Later team execution independently reproduced the Rust integer-ordering and timestamp-looking String cases using the exact-head prebuilt `super-dev` binary. The same [semantic-probe report](semantic-probes.md) records the wide-index scoring panic, empty-array universal-filter candidate loss, and limit-before-authorization truncation. These are Rust application executions; no Go database executable was run. The Rust side of the mixed numeric equality comparison remains source-derived.

This argues for separate schema-level comparator operations in the planner's semantic contract rather than using Vive's built-in equality/order for every database value. It also argues for preserving both implementations in the differential harness: disagreement should force an explicit decision and a new expected-result fixture, not silently make one implementation the truth. The port must not advertise a behavior change or bug repair as a language-performance improvement.

## Source references

Links use the audited Go or Rust commit, not a moving branch.

- [G1: Request entry and transaction lifetime](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/store.go#L31-L85).
- [G2: AST parse, transaction-specific schema, validation, schema commit/discard hooks](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/request/graphql/parser.go#L60-L187).
- [G3: Operation selection and fragment-aware field ordering](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/request/graphql/parser/request.go#L26-L170).
- [G4: Mapping and dependency resolution](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/mapper/mapper.go#L54-L235).
- [G5: Expansion/wiring order](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/planner.go#L160-L290), [pending versus wired select state](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/select.go#L53-L99).
- [G6: Index policy](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/index_helpers.go#L80-L238).
- [G7: Scan construction, migrations, CIDs, index exclusion](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/select.go#L256-L415).
- [G8: Fetcher composition](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/fetcher/wrapper.go#L143-L181), [authorization check](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/fetcher/permissioned.go#L57-L84), [materializing sort](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/order.go#L163-L195).
- [G9: Node protocol](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/planner.go#L35-L71), [Volcano description](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/doc.go#L12-L40).
- [G10: Driver, cleanup, and plan entrypoints](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/planner.go#L794-L934), [operation collection/close](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/operation.go#L69-L125).
- [G11: Serial fan-out and shared-source wiring](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/multi.go#L72-L219), [mutation/shared scan comments and wiring](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/multi.go#L254-L300).
- [G12: Counted shared scan protocol](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/scan.go#L594-L686).
- [G13: Mutation order regression cases](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/tests/integration/mutation/mix/with_multiple_operations_test.go#L21-L89).
- [G14: Ready indexes](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/collection.go#L137-L149), [transactional epoch lookup](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/fetcher/indexer.go#L31-L62).
- [G15: Cross-field OR fallback and predicate extraction](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/fetcher/indexer.go#L88-L153).
- [G16: Migration/filter regression fixture](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/tests/integration/collection_version/migrations/query/with_filter_test.go#L26-L107).
- [G17: Parent versus child relation filter semantics](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/planner.go#L481-L524).
- [G18: Shared-CID query fixture](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/tests/integration/query/simple/with_cid_shared_field_test.go#L21-L45).
- [G19: Missing-property carrier](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/key.go#L3-L20), [JSON property lookup](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/mapper/targetable.go#L66-L85), [inequality](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/ne.go#L3-L17), [not](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/not.go#L3-L10).
- [G20: Hidden rows and mapping](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/core/doc.go#L29-L40), [group offsets/limits](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/group.go#L149-L201), [hidden-aware aggregate](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/aggregate.go#L48-L64), [stable sort](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/values.go#L79-L114).
- [G21: Row clone and schema mapping](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/core/doc.go#L26-L157).
- [G22: Container copy](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/container/container.go#L47-L54), [cache clone on read](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/pipe.go#L47-L82).
- [G23: Aggregate back-reference wiring](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/planner.go#L189-L203), [recursion guards, close policy, and aggregate execution](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/top.go#L23-L185).
- [G24: Cleanup/fan-out regressions](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/close_propagation_test.go#L23-L166), [join partial-init/close implementation](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/type_join.go#L542-L574).
- [G25: Lens filter/field handling](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/lens/fetcher.go#L124-L159), [lazy migration and writeback](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/lens/fetcher.go#L166-L218), [datastore writes](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/lens/fetcher.go#L352-L386).
- [G26: Group close](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/group.go#L137-L144), [dataSource close](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/arbitrary_join.go#L93-L108), [sequence close](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/sequence.go#L98-L105), [orphan point-lookup close](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/orphan_point_lookup.go#L116-L123).
- [G27: Exact integer comparison](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/gt.go#L34-L49), [mixed numeric equality roundtrip](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/numbers/equality.go#L3-L25), [string equality](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/connor/eq.go#L64-L68).
- [G28: Row plus error in a current test](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/close_propagation_test.go#L127-L149), [select error handling](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/select.go#L164-L195), [limit error handling](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/limit.go#L68-L89), [parallel merge error handling](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/multi.go#L167-L180).
- [R1: Rust condition interpretation, ordering, selector, tie behavior and scores](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L100-L443).
- [R2: Rust filter-to-scan conversion](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/filter_to_scan.rs#L86-L581).
- [R3: Rust array/JSON condition parsing](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/types.rs#L148-L275).
- [R4: Rust index-value normalization](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/values.rs#L7-L158).
- [R5: Rust final index selection and ordering-prefix extension](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/index_methods.rs#L22-L120).
- [R6: Rust adaptive probing and estimate scope](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L19-L139).
- [R7: Rust estimate scheduler regression tests](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate_tests.rs#L117-L213), [selector estimate/tie tests](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/tests.rs#L613-L666).
- [R8: Rust residual-filter wiring](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/mod.rs#L438-L460), [clearing unsafe early limits](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/index_scan.rs#L86-L97).
- [R9: Rust mixed numeric/string equality and numeric ordering](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L9-L95).
- [R10: Probe outcome contract](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/fetcher.rs#L379-L394), [entry/work-budget counting](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/read/index_count.rs#L12-L129).
