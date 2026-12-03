# First Rust DefraDB substitutions

The first planner experiment replaced the Rust `can_be_ordered_by_index` helper with a checked Core procedure. The candidates and work assignments below record that pilot. To inspect the caller that borrows query paths and index fields, start with the [port guide](https://github.com/vive-code-lang/defradb) and [ordering procedure](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/index_order_prefix/ordering.vive).

The inspected Rust source is `sourcenetwork/defradb.rs` at
`76e33a06a85d4e5108a59f2aac92070df70e51de`. This is the study pin, not an assertion
that Shahzad has selected it as the permanent comparison baseline. The older
`53981f6` application-size measurements describe a different revision and are
not performance results for these substitutions.

Our team owns **Core**, the low-level language, checker, native emitter and
systems libraries. Shahzad's team owns **Surface**, the higher-level syntax,
parser, frontend and lowering. Surface initially emits Core source through a
temporary bring-up connector. The published Surface directory at Vive
`e0e71a5` documents that boundary; it does not yet contain a Surface compiler.

## Ranked candidates

| Order | Replaceable Rust component | Boundary and reason | What must stay in Rust initially |
| --- | --- | --- | --- |
| 1 | [`can_be_ordered_by_index`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L227) | Ordered field identities, path lengths and direction bits in; usable/reverse result out. Loops, arrays and early exits fit Core today. | Exact-name interning, schema ownership, planner and index execution. |
| 2 | [`extract_field_conditions` and `can_use_index`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L101) | Structural filter and index catalog in; extracted conditions and eligibility out. Exercises recursive traversal and representation contracts. | Query parsing and execution. Unsupported expression/value kinds take an explicit Rust fallback. |
| 3 | [`estimate_filter_indexes` / `probe_indexes`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/estimate.rs#L34) | A stepwise controller selects each index and scan cap; Rust returns count/unavailable/error. Exercises resumable control without moving the storage engine. | Snapshot ownership, constructing scans, async `estimate_index_scan`, and error transport. |
| 4 | [`select_best_index_with_estimates` and scoring](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L351) | Structural catalog, filter and optional counts in; selected index out. A wider useful planner substitution after eligibility is established. | Fetching estimates and executing the selected plan. Do not pass pre-scored candidates and call that a planner port. |

For the probe controller, preserve shape-winner-first order, the 32-entry and
1024-entry phases, `min(cap, saturating_add(count, 1))`, and discarding all
partial estimates when any probe is unavailable. An error remains an error.
`count == cap` is a capped observation, not a completed cardinality. Compare
the entire sequence of `(index, cap)` calls as well as the winner.

For scoring, preserve first-input tie behavior and the requirement that all
usable indexes have estimates before counts decide the winner. The source's
`10 - i as u32` score has an underflow case on long covered indexes; keep that
existing behavior explicit instead of silently introducing saturation or a
field-count restriction.

## First pilot contract

The ordering helper is called by both root and child planning in
[`builder/index_methods.rs`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/index_methods.rs#L112).
It accepts a nonempty ordering only when its fields exactly match an index
prefix and every requested direction either matches or opposes the corresponding
index direction consistently. Mixed absolute directions are valid. Duplicates
and unused index suffixes must remain intact. A nested or empty field path is
rejected; an empty field name is a valid name.

The [Core source](../../../core/bench/defradb-ordering/ordering.vive) consumes one
owned word buffer and returns it unchanged with a result word. The packed input
is:

```text
order_count, index_count,
order_count * (path_length, first_field_symbol, descending),
index_count * (field_symbol, descending)
```

An exact-name interner shared by both sequences supplies symbols. It must not
case-fold, normalize Unicode, split dotted names, reorder or deduplicate fields.
Only path length and the first component affect this helper; the original Rust
objects retain the complete path. Directions are zero or one. Results are
`0 = unusable`, `1 = forward`, `2 = reverse`; a Core error exit is distinct from
an ordinary unusable result. The native callable boundary is owned by Core and
must be checked before attaching the Rust adapter.

The adapter marshals data; it must not decide whether fields or directions match.
Replacing only the final comparison after Rust has done the algorithm would
not exercise the intended substitution.

Do not fold the filtered-order helper into this pilot. Rust epsilon equality
does not imply a single physical Float64 index key. For example, `0.5` and
`0.5000000000000001` can satisfy the same equality predicate while occupying
different physical prefixes. Skipping that prefix may lose rows or produce an
incorrect requested ordering. Keep predicate and physical-key guarantees
separate.

## Validation and measurement

The unchanged extracted Rust ordering helper was independently run locally
with Rust 1.96.0 against 251,199 declarative-oracle cases: 250,727 rejected,
240 forward and 232 reverse. This confirms the reference helper and the shared
symbol projection. It is not a Vive execution or full-crate integration result.
The independent corpus also covers empty/nested paths, duplicate fields, long
suffixes and distinct Unicode spellings.

The generated native Core export now passes the same corpus on macOS arm64.
The local harness also passes four truncated-buffer/error-sentinel cases and
128 concurrent calls. See the [pilot measurement](../../../core/bench/defradb-ordering/README.md#first-native-measurement)
for raw timing data and its limitations. The DefraDB workstream also validated
actual root and child planner calls with the replacement enabled: 251,199
original-string cases and 97 planner tests passed. The
[portable patch and reproduction notes](../../../core/bench/defradb-ordering/integration/README.md)
retain that experiment. It checks typed `IndexScanParams`, reverse flags and
fetched row order. An explain-only call counter is insufficient:
`TypeJoinMany` explain code calls the helper too.

Measure three paths on the same host, input corpus and optimization policy:

1. The unchanged Rust helper on native Rust objects.
2. A Rust implementation on the same packed input as Vive.
3. The compiled Core implementation on packed input.

Report packing/interning and allocation time separately from function time,
and make packing plus the Core-owned input copy the primary complete-call
comparison against direct Rust. Record cold compilation, final retained
code size, and planner-level latency once integrated. Include forward, reverse,
early-rejected and late-rejected inputs. A tiny helper can lose to FFI or packing
overhead; that is a useful compiler/interface result, not a reason to hide the
cost. The first shared-Mac samples show that repeated packing dominates this
small helper. Reuse field identities and packed schema data, then test a larger
decision across the boundary. No speedup, complete database substitution or
new deployment-size result has been established by this document.

The initial Core port is written, checked and executed inside the Rust query
crate. The test fetcher simulates physical index ordering; the experiment does
not establish full storage-engine behavior or database throughput. Linux
measurements corroborate the packing cost: at 16 matching fields, direct Rust
took 34.7 ns per call, prepacked Vive including its copy took 78.4 ns, and
packing plus Vive took 1,202 ns. These are synthetic helper measurements, kept
separate from planner correctness and from the noisier Mac samples.

## Work split

- Entrypoints owns the pilot Core source, packed adapter/benchmark harness and
  this candidate selection.
- Core owns the callable native export, runtime boundary and compiler changes.
- DefraDB owns the independent corpus and real root/child planner validation in
  an isolated pinned Rust checkout.
- Surface owns high-level authoring and the temporary Core-source emission
  connector. It can use the same helper as its first end-to-end lowering case.

Change the shared calling convention together. Keep both upstream DefraDB
checkouts and unrelated Core/Surface work intact.
