# Plain index-ordering pilot: reference cases

This is an independent conformance input for `can_be_ordered_by_index`, not a
Vive implementation or a database benchmark. `check.py` compiles the unchanged
helper extracted with `git show` from Rust commit
`76e33a06a85d4e5108a59f2aac92070df70e51de`, using minimal structs for the fields
the function reads. It compares the helper with a declarative Python oracle
after the proposed shared field-name interning step.

Run from the Vive repository root:

```sh
python3 docs/vive/research/defradb-2026-10-25/ordering-oracle/check.py \
  --rust-repo .research-cache/defradb-rust-20261025 \
  --result /tmp/ordering-result.json
```

Add `--cases /tmp/ordering-cases.jsonl` to export the same cases for a candidate
implementation. The `wire` field uses `direction:path_ids;...|direction:field_id;...`.
It is a test transport, not the proposed native ABI. `expected` contains
`[usable, reverse]`. Names are interned together across both inputs; zero is a
valid ID, and an empty path is distinct from a path containing ID zero.

The recorded run in [result.json](result.json) used Rust 1.99.1 and passed
251,199 cases: 250,727 rejected, 240 forward, 232 reversed. The exhaustive part
covers order and index lengths zero through three, two names, path lengths
zero through two, both directions, repeated fields, and extra index suffixes.
Additional cases cover lengths 4, 11, 12, and 64, empty names, literal dotted
names, case differences, and canonically equivalent but byte-distinct Unicode.
Only the extracted helper and the symbol projection ran. The full Rust crate,
GraphQL execution, and future Vive implementation did not run in this test.

## Exact contract

For order length `m`, index length `n`, order paths `P[i]`, requested descending
bits `d[i]`, and index fields/direction bits `(f[i], e[i])`, require:

1. `0 < m <= n`.
2. Every `P[i]` has exactly one component and that component equals `f[i]`.
3. All `d[i] XOR e[i]` have the same value.

If those hold, return `(true, common_orientation)`; otherwise return
`(false, false)`. In particular, mixed absolute directions are allowed. Repeated
field names are preserved, and the unused index suffix has no effect. The
helper reads no vector-index kind, uniqueness, index name, or ID metadata.

These facts follow from the [pinned helper](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L227-L268).
The ordinary Rust `OrderBy::is_empty` checks its condition vector, as modeled
by the harness. This does not establish a general Rust layout ABI.

The native wrapper must preserve sequence order, duplicates, full lengths,
exact name equality, and the two valid direction values. Interning must not
normalize Unicode, case-fold, or split a literal dotted name. Unsupported ABI
sizes must fall back or fail explicitly, never truncate.

## Keep the filtered extension separate

An `_eq` predicate does not establish a fixed physical prefix. Consider rows
`A = (a: 0.5, b: 2)` and `B = (a: 0.5000000000000001, b: 1)`, index `(a ASC,
b ASC)`, filter `a == 0.5`, and requested order `b ASC`. Both rows satisfy the
Rust epsilon predicate, but their physical Float64 keys differ. A complete
index traversal gives `A, B`; sorting by `b` gives `B, A`.

This is a source-derived counterexample for a *complete* candidate stream,
not a new database reproduction. The existing exact-prefix scan may instead
omit B, the membership problem already recorded in the study. Widening the
candidate range without revisiting the ordering claim would expose the order
problem. Retaining a sort alone does not repair missing candidates.

The [filtered-order helper](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L278-L314)
currently treats qualifying scalar equality syntax as fixed. The
[comparison](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L15-L20)
and [physical encoding](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/encoding/float/mod.rs#L86-L104)
do not establish that fact. Skipping an index component requires its physical
encoding to be constant over the emitted stream. Removing a requested ordering
term also requires constancy under that ordering comparator. Keep the sort
until the relevant condition is established.

The contract and boundary cases were independently reviewed by the
`ordering_oracle` agent. The filtered-prefix counterexample was independently
derived by `filtered_order_guard`; source references were then checked by the
parent research workstream.
