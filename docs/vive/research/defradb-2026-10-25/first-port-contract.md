# Proposed first DefraDB–Vive planner contract

This is an implementation-ready design outline, not implemented ABI or language syntax. It refines the [main synthesis](../../19-defradb-language-design.md) against Rust `76e33a06a85d4e5108a59f2aac92070df70e51de`. All tests below are proposed. No source changes, builds or tests were performed for this contract.

## 1. What moves, and what remains Rust

**Stage 1** owns recursive condition interpretation, scalar-index eligibility, shape scoring, estimate-sensitive candidate choice and composite-order compatibility. It receives the real filter tree and catalog; Rust must not precompute eligible candidates or scores. A precomputed-score argmin remains a separate ABI smoke test. Stage 1 returns `Candidate`/`NoCandidate` and order facts; it does not certify a complete scan.

**Stage 2** optionally moves the pure probe controller while Rust performs I/O. **Stage 3** extends the interface to full root scan construction/fallback, typed normalization, bounds and residual requirements. These are expansions of the same scalar-index slice, not prerequisites for the Stage 1 experiment.

Rust retains parsing/GraphQL validation, query/transaction snapshot ownership, schema acquisition, index readiness observations, actual estimate probes, concrete `PlanNode` construction, authorization, execution and response formatting. No Rust `Future`, trait object, `Vec`, `String`, `Arc` or language-native enum crosses the C boundary.

At Stage 1, Rust retains context-specific orchestration and calls the ported helpers. When Stage 3 replaces the complete root index-policy path, preserve its actual sequence: filter choice, possible upgrade to a wider prefix-compatible index that supplies more ordering, scan conversion, OR fallback, then order-only fallback. Child selection has different policy and return semantics; give it a separate entry point when ported instead of changing its meaning to fit the root function. [S1]

The ordinary scalar-index pass classifies vector indexes as the current code does; it does not replace vector/BM25 planning. This is a declared slice, not a whole query-engine replacement.

### Exact replacement inventory

| Stage | Current Rust implementation | Responsibility that moves |
| --- | --- | --- |
| 1 | [`extract_field_conditions`, `can_use_index`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L101-L218) | Interpret the original condition tree and determine eligibility; do not precompute this in the adapter. |
| 1 | [`select_best_index_with_estimates`, `score_index_for_filter`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L351-L443) | Preserve shape scoring, all-counted gating and input-order ties. |
| 1 | [`can_be_ordered_by_index`, `can_be_ordered_by_filtered_index`, `filtered_index_order_prefix`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L227-L332) | Prove the limited ordering fact currently returned; preserve scalar equality-prefix rules. |
| 2 | [`estimate_filter_indexes`, `probe_indexes`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L34-L95) | Extract only candidate ordering, phase/cap updates and observation handling into the pure controller. Rust still prepares scans and awaits probes. |
| 3 | [`filter_to_index_scan`, `or_filter_to_index_scan`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/filter_to_scan.rs#L86-L616) | Construct complete scan descriptors, retain fallback and preserve residual/limit semantics. |
| 3 | [`values.rs`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/values.rs#L7-L158) | Move schema-directed numeric, DateTime and JSON-path conversion together with scan construction. |

The [root and child call sites](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/index_methods.rs#L21-L174) remain distinct. At Stage 1, replacing leaf helpers does not move root orchestration, filtered ordering upgrades, OR fallback, `show_deleted` handling, or child fetcher checks. Include those existing call sites in integration fixtures without claiming they have been ported.

## 2. Input: a structural typed view, without hidden planning

The adapter turns existing Rust objects into flat, immutable tables. Preserve source order, including collection index order and object/array iteration order, because current selection and range construction can depend on it. Interning names into symbols is allowed; sorting, deduplicating predicates, picking bounds, reducing logical operators or schema-directed numeric conversion is not.

Illustrative C vocabulary:

```c
struct VdRange { uint32_t first, count; };
struct VdId { uint32_t present, value; };  /* zero is a valid ID */
struct VdBytes { const uint8_t *data; size_t len; };

struct VdExpr {
    uint32_t tag;       /* Object, Array, Null, Bool, I64, U64, F64, Text */
    uint32_t aux;
    uint64_t bits;
    struct VdRange children;
};
struct VdObjectEdge { uint32_t symbol, value_expr; };
struct VdIndexField { uint32_t field_symbol, descending; };
struct VdIndex {
    uint32_t stable_id, kind, unique;
    struct VdRange fields;
};
struct VdOrderTerm {
    struct VdRange field_path;
    uint32_t direction;
};
```

`VdExpr` is a **structural** AST. In particular, the adapter does not turn raw nested JSON objects into a precomputed list of indexable field conditions. Vive interprets `_and`, `_or`, `_any`, `_all`, `_none`, field paths and operators. Text spans index a UTF-8 byte pool; arbitrary bytes use a distinct pool/tag when required. `bits` transports integer/float bits without passing through a floating conversion. An absent filter is `VdId{0,...}`; a present null expression is a different state.

The omitted top-level input record supplies typed pointers/counts for expression nodes, object edges, array-child IDs, symbols, catalog fields and field kinds, index descriptors, order terms and optional estimates. Catalog fields preserve scalar kind, array/nullable shape and any information the original normalization reads. A numeric literal's source representation stays distinct from the index field's representation. At Stage 3, Vive performs the current schema-directed conversion, including Float32 rounding and DateTime interpretation; at Stage 1 that conversion stays in Rust scan construction. The existing JSON converter tries i64 before f64; preserve that conversion policy rather than treating an unsigned JSON integer as a new exact database numeric type. [S9]

Stage 1 supplies only the filter/catalog/order/estimate data its helpers read. Rust retains `show_deleted`, cursor and point-lookup gating, fetcher-readiness checks and caller-specific fallback orchestration. Stage 3 adds those existing request facts, optional limit/offset and collection identity to the complete root-policy input. Host observations must not be confused with a precomputed candidate decision.

For repeated symbols, ordinal interning is sufficient. IDs are stable **within the retained input/catalog owner**, not persistent database IDs. `u32` table indices are a candidate compact representation: a measured large-plan corpus must determine whether they are adequate. Exceeding a supported representation is an explicit size/budget error, never integer truncation. None of these structs is a persistent wire format.

The structural AST is finite and acyclic, established by construction from the Rust-owned input. The callable contract must also state total table/field counts, scratch capacity and permitted traversal work, rather than relying on async cancellation to preempt native computation. Equalize admission in the Rust adapter control. In a live hybrid, an input outside this component's representation/work budget returns to the retained Rust path unless an existing product limit already specifies the corresponding error; the port must not silently reduce supported query behavior.

## 3. Output: a decision with exact scope

Stage 1 returns `Candidate(index_id)` or `NoCandidate`, optionally with diagnostic score facts. A separate order helper returns whether the specified index provides the requested order, direction, and the prefix information required by the caller's existing policy. `NoCandidate` is a successful helper result; Rust may still choose an ordering-only index. A `Candidate` is **not** an executable scan: the existing Rust `filter_to_index_scan` can still reject it. [S1] [S2]

Stage 3 adds a tagged full-root result:

- `FullScan`: the complete policy found no supported index scan, with the original residual filter still required.
- `IndexScan`: an index ID; Exact/Prefix/Range/In/Or scan descriptor; normalized value references; inclusive/exclusive/unbounded bounds; direction; optional limit/offset; any value filter; and whether requested ordering is established.
- `PlanningError`: a typed error with an input subject ID and owned diagnostic bytes where needed.

Only return `IndexScan` after the ported conversion establishes that result. Null/JSON/array fallback is observable behavior, not a missing optimization. Residual filters reference the immutable input AST or a copied result AST. Preserve the original residual until an independently tested reduction proves an equivalent replacement. An outer permission filter and an inner value filter are separate concerns. Do not mark a limit safe merely because an index provides order: preserve the current residual/limit rules and leave later operator decisions with Rust. Cursor seek identity must still refer to the actual selected index. [S3] [S4]

Neither stage returns pointers to temporary Rust values. Rust resolves stable IDs while it owns the input. At Stage 3 it copies normalized output values into ordinary owned scan structures before releasing planning buffers. That materialization cost is measured.

## 4. Minimal native calls and ownership

```c
struct VdArena { uint8_t *data; size_t capacity, used; };
struct VdPlanInput;  /* the flat tables described above */
struct VdChoiceOut; /* Candidate(index ID), NoCandidate, or error */
struct VdOrderOut;  /* order support, direction, prefix facts, or error */

/* Stage 1: Rust still orchestrates selection and scan construction. */
uint32_t vive_choose_index(const struct VdPlanInput *,
                          struct VdArena *scratch, struct VdChoiceOut *);
uint32_t vive_plain_index_order(const struct VdPlanInput *, uint32_t index_id,
                               struct VdArena *scratch, struct VdOrderOut *);
uint32_t vive_filtered_index_order(const struct VdPlanInput *, uint32_t index_id,
                                  struct VdArena *scratch, struct VdOrderOut *);

/* Stage 3: add owned variable-size scan-description output. */
struct VdPlanOut;
uint32_t vive_plan_root_index(const struct VdPlanInput *,
    struct VdArena *scratch, struct VdArena *result, struct VdPlanOut *);
```

Separate plain/filtered order exports preserve the existing helper distinction without an implicit mode. Stage 1 needs only scratch plus fixed-size outputs. Stage 3 introduces the result arena when variable-size scan data crosses the boundary. These declarations are illustrative; generated layouts supply the full types.

Stage 1 errors also use fixed-size output: an error code, subject/input IDs and bounded scalar context. Rust formats the existing category/message from those fields and the retained input, copying any needed text before releasing its owner. No error contains a pointer into scratch. If a later case requires arbitrary generated diagnostic bytes, add a result arena for that entry point rather than silently returning a borrowed temporary string. Stage 2 host errors remain Rust-owned and cross the controller as opaque error IDs.

Every entry is a synchronous `extern "C"` call. The Rust caller owns all buffers. Input memory is immutable for the call; scratch/result/output are exclusive and disjoint from input and each other. Vive retains no pointer, calls no host callback, starts no worker/runtime and performs no I/O. Scratch becomes invalid immediately on return. Result offsets remain valid until Rust resets that result arena. The library has no allocator-specific result destructor in this design.

On insufficient capacity, return `NeedCapacity` and the needed capacity or a monotone growth hint; publish no usable decision. Rust may resize and rerun because the pass is pure. Start with this simple model and measure whether double work is material before introducing library-owned allocations. The caller can reuse per-worker arenas after each plan, but an arena cannot be reused while a result is being materialized.

The raw entry point assumes its pointers name the advertised live memory; no runtime can validate an arbitrary dangling pointer. The Rust unsafe wrapper proves provenance, alignment, lengths, tags and table-reference bounds before constructing safe Vive views. It derives layout from the generated header rather than copying it manually. Normal callers receive a safe typed function.

## 5. Failure and trap policy

Keep these outcomes distinct:

1. **Normal absence/fallback:** Stage 1 `NoCandidate` and Stage 3 `FullScan` are success. Neither is a query error, and they do not mean the same thing.
2. **Recoverable planning/query error:** preserve its category, message and subject through the Rust adapter. A successful ABI call can still carry this result.
3. **Integration/capacity error:** invalid encoded tables, unsupported representational size or insufficient scratch/result capacity; no partial decision becomes executable.
4. **Internal arithmetic fault:** return a typed failure; never emit a process-killing C trap from the embedded component.

Rust's existing FFI catches Rust panics. That does not catch a trap emitted by Vive's current C backend. Before embedding, prove arithmetic safe in admitted domains or lower checked failures to results. No unwind crosses C, and no silent wrapping/fast-math change is allowed to produce a different plan. [S5]

The current `10 - i as u32` scoring expression underflows at a twelfth consecutively covered field. The parent investigation has now confirmed this with a live exact-head probe; that is later evidence, not a test run for the original FFI/source audit. A faithful port must not silently repair it by choosing a new integer policy. Record this regression input explicitly. Either preserve host-surviving internal-error behavior through a result or first agree on a corrected policy and compare a corrected Rust control. The interface must support the failure either way; the unsafe wrapper must not impose an undocumented eleven-field query limit. [S6] The later [semantic probe record](semantic-probes.md) also confirms an empty-array/String candidate-loss case. It reinforces why Stage 1 `Candidate` must not be presented as a valid scan or an end-to-end query result.

## 6. Snapshot and metadata lifetime

The safe Rust function borrows a `PlanningInputOwner` which retains the mapped query, collection metadata and existing query/transaction context. Its output indices are meaningful only with that owner. It does not claim to lock arbitrary future schema changes.

For the optional probe controller, the owner stays alive across Rust's asynchronous probe. Each subsequent step refers to the same catalog, filter and snapshot/fetcher context. No borrow crosses foreign suspension: each C call completes before Rust awaits. Do not attach estimates from another filter, collection or cursor request. Current `SelectEstimates::for_select` checks those associations, and cursor requests skip estimates. [S7]

After the result is translated, the ordinary Rust executor retains the metadata/snapshot obligations it already had. If execution requires revalidation on a newer snapshot, use that existing path; a numeric index ID is not a lifetime proof.

## 7. Optional pure probe controller

At Stage 2, Rust still prepares candidate scan descriptors with its existing converter and keeps a map from opaque probe IDs to those descriptors; the Vive controller chooses probe order and caps. Stage 3 can later supply those same descriptors. Expose `begin` and `step` over caller-owned state bytes containing only indices, phase/cap values and observations. No pointer or future is stored. The state is exclusively owned until completion or cancellation. `NeedCapacity` publishes neither a usable output nor a committed state transition: preserve the old state and observation so the caller can resize and repeat, or write the next state into a separate result buffer and install it only on success.

```text
begin(input) -> Ask(probe_id, cap, state) | Done
step(state, observation)
    -> Ask(probe_id, cap, state)
     | Done(estimates)
     | Unavailable
     | HostError(error_id)
```

Rust performs each requested `estimate_index_scan` under the retained input owner. Preserve the shape-winner-first order, 32-entry preliminary phase, cap shrink to best count plus one, 1,024 final phase and full partial-result discard on unavailable estimation. A host error remains an error; it must not become `Unavailable`. [S7]

Crucially, `count == cap` means **capped or unfinished**, not necessarily a cardinality lower bound. The storage counter spends budget on empty IN/OR probes and reports `cap` for unfinished or unsupported scans. The controller may distinguish `BelowCap(count)` and `Capped` internally, but must reconstruct the exact current numeric observations when comparing with Rust. [S8]

Cancellation between asks simply discards owned state; there is no Vive work pending. Whether the Rust probe itself can be cancelled and has released its cursor remains the host's resource contract.

## 8. Acceptance and experiments

Use three paths over identical fixtures and snapshots:

- **Direct Rust:** existing helpers and policy orchestration.
- **Adapter Rust:** structurally encode/decode the same input, then invoke the same original Rust policy; this isolates projection/layout mistakes.
- **Adapter Vive:** same encoded input and result translation, with Vive implementing the policy.

At Stage 1 compare candidate identity/absence, condition and eligibility results, order/prefix/direction facts and errors. Run those helpers through the unchanged Rust orchestration and scan conversion, then compare end-to-end query rows/order/errors. At Stage 2 also compare every probe request, cap and observation. At Stage 3 compare scan kind, normalized value bits, bounds, residual requirement and limit/offset before executing descriptors in the unchanged Rust engine. Do not accept equality of EXPLAIN strings alone.

End-to-end witnesses must distinguish document identity, result multiplicity, specified ordering, and cursor continuation on an unchanged snapshot. Set equality alone can hide duplicate rows or broken page boundaries. Test ties according to the API's documented ordering guarantee; do not invent a new tie rule. A limit counts visible result rows after the required membership and authorization filters, not merely candidate index entries.

Use the [independent controls](independent-controls.md) as distinct fixtures: nontransitive Float64 equality versus exact indexed lookup; failing ordinary limit/offset; passing visible-row cursor pages; and tied-key identity/multiplicity on a fixed snapshot. A positive result in one pagination API must not excuse a failure in another. The supplied finite-list model states ordering/occurrence assumptions explicitly and does not certify a physical scan.

The corpus must include empty catalogs, missing/zero/capped estimates, complete ties with index permutations, 12+ fields, mixed directions, equality-fixed prefixes, skipped fields, nested AND/OR, null/missing JSON, arrays and quantifiers, Float32 conversion, large integers, DateTime, deleted documents, residual filters and cursor-index identity. Reuse existing regression fixtures and independent Go compatibility cases. Test scratch exhaustion and reuse, empty spans, tagged-value roundtrips and a result materialized after scratch reset. No test should dereference a fabricated invalid pointer.

Measure packing, pure planning, result translation, probe work, allocations, and complete query latency separately. Compare flat tagged nodes versus compact arenas and input-copy versus borrowed-view adapters. These are open representation experiments, not reasons to freeze syntax. Count the Rust host and shim in deployment size.

For Wasm, retain the semantic tables but generate its physical adapter. A separately instantiated module has its own linear memory: use copied tables/offsets or deliberately link into the same module; do not reinterpret native pointers. Preserve 64-bit values using binary bits or JS BigInt, never JS Number. Recreate host typed-array views after memory growth, or preallocate and prohibit growth during this pure call. Rust/JS keeps the asynchronous probe and page runtime; the Vive controller stays synchronous.

## References

[S1]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/index_methods.rs#L15-L174
[S2]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/filter_to_scan.rs#L63-L137
[S3]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L13-L88
[S4]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/traits.rs#L89-L117
[S5]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/lib.rs#L124-L147
[S6]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L383-L443
[S7]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L19-L139
[S8]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/read/index_count.rs#L12-L129

[S9]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/values.rs#L7-L158
