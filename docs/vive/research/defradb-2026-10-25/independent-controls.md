# Independent Float64 and pagination controls

An independent Vive Core review extended this study on 25 October 2026. It used the same exact-head Rust `super-dev` CI executable as the original probes, source `76e33a06a85d4e5108a59f2aac92070df70e51de`. The recorded version confirms that commit. These are additional application executions, not a performance test, full parity result or a new database build.

The driver uses one worker, memory storage, local document ACP, no P2P/keyring, a fresh temporary root and a dynamically selected loopback port. It terminates only its own node; the recorded exit is zero. The owner key is created in memory and is not retained in the observations. The parent study inspected the driver, complete JSON results and relevant pinned source; it did not rerun these experiments.

- [Independent driver](independent-controls/cursor_probe.py)
- [Complete raw observations](independent-controls/cursor-results.json)
- [Attribution and configuration](independent-controls/provenance.json)

## 1. Float64 predicate equality is nontransitive

The review stored three adjacent binary64 values in one initially unindexed `Float64` field:

| Label | Stored value |
| --- | --- |
| x | `0.5` |
| y | `0.5000000000000001` |
| z | `0.5000000000000002` |

It queried `_eq` against each value, then created only the field index and repeated the identical queries on the same documents.

| Filter | Without index | With index |
| --- | --- | --- |
| `_eq: x` | x, y | x |
| `_eq: y` | x, y, z | y |
| `_eq: z` | y, z | z |

Unfiltered controls retain all three exact values before and after indexing. Execute-explain for `_eq:y` changes from zero index fetches/three document fetches to one index fetch/one document fetch. This provides a sixth defect family beyond the original five: index creation changes result membership for Float64 equality.

The source compares numeric operands exactly when both are represented as i64; otherwise it uses `abs(a-b) < f64::EPSILON`. At 0.5, one adjacent-value spacing is half that absolute epsilon: x matches y, y matches z, and x does not match z. [Pinned comparison implementation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/mapper/filter/eval/operators.rs#L11-L23).

This has a precise consequence. No single exact key function K can satisfy `predicate_equal(a,b)` if and only if `K(a) = K(b)` for this relation, because exact key equality is transitive. Choosing a clever canonical encoding cannot repair that contradiction. If approximate query equality is intended, the index needs covering candidate retrieval, such as a range, plus the declared residual predicate, or a fallback. If exact schema equality is intended, that is an explicit semantic correction. The experiment establishes the mismatch; it does not choose the product's normative policy.

For Vive, do not treat an arbitrary predicate as an equivalence relation suitable for hash keys, exact index keys or equality-based rewrites. Ordinary exact equality, approximate comparison, total ordering and encoding congruence need separate library contracts. Type-safe values alone do not supply those laws.

## 2. Ordinary limit/offset and cursor pagination differ

A quiescent collection contains four rows ordered by rank: A, B, C, D. The anonymous caller can see A and D; B and C are owner-only. The same collection is tested before and after adding a rank index.

| Anonymous query | Before index | After index |
| --- | --- | --- |
| Unlimited ordered read | A, D | A, D |
| Ordinary `limit:2` | A, D | A |
| Ordinary `offset:1, limit:1` | D | empty |

The owner control sees all four rows. These results independently reproduce and refine the original authorization/limit defect: early counting of candidate index entries changes the visible row window. No unauthorized row was returned in this experiment.

The tested cursor path behaves correctly on the same indexed data:

- `first:1` returns A with `hasNext:true`; continuing returns D with `hasNext:false`.
- `first:2` returns A and D with no next page.
- Repeating the first page gives A and the same continuation behavior.

This distinction is supported by source. `PermissionFilterNode::set_cursor_seek` removes `fetch_limit` before passing the seek down, and refuses a bounded cursor fetch limit. Ordinary order-only selection passes the query's limit/offset into scan parameters. [Cursor permission-filter behavior](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/permission_filter.rs#L361-L372), [ordinary order-only selection](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/index_methods.rs#L109-L115).

A separate unrestricted tied-key collection visits all four document IDs exactly once in four one-row pages. That is a positive control for this fixed dataset, not a proof for concurrent updates, schema/index changes, reverse pagination or every tie pattern. Keep ordinary limit/offset and cursor-page acceptance lanes separate.

## 3. A small model states the missing assumptions

The review supplied [PlannerLaw.lean](independent-controls/PlannerLaw.lean), a finite-list study model. It models the candidate scan as an order-preserving, occurrence-preserving selection from one source list, and combines residual and visibility checks in a pure acceptance predicate. Under those assumptions, filtering candidates produces exactly the reference visible list if and only if every accepted row is retained. Applying offset/limit after that equality preserves the page. The supplied refill lemmas also state when a raw visited-prefix budget is sufficient: it has already found the required number of accepted occurrences, or the entire unseen suffix accepts none. `hasNext` needs an additional accepted occurrence or evidence of exhaustion. The model uses natural-number counts; a machine adapter must represent offset/limit sums or explicitly handle overflow.

The assumptions matter. A physical scan can duplicate occurrences, change ordering, fail, observe another snapshot or perform effects. The model does not certify those behaviors. Its examples show both early-limit failure and why equal sets of IDs can still produce different pages when one stream duplicates a row. The originating review reports checking the file under Lean 4.19; this parent study inspected its source and did not rerun the checker. It is not a proof of the database, the Vive compiler, the foreign boundary or the generated C.

The practical acceptance tuple is therefore: membership, multiplicity, documented order, visibility stage, snapshot validity and continuation behavior. Candidate completeness is essential but only sufficient under the other stated assumptions.

## Reproduction

Copy the driver to a new scratch working directory and set `DEFRA_PROBE_BINARY` to the exact CI executable identified in [the original artifact receipt](semantic-probes/artifact.json). Run `python3 cursor_probe.py` there; it writes `cursor-results.json` in the current directory. Preserve the original observations. The driver requires the same CLI and schema/query API as the pinned source. Compare explicit rows and page metadata; its process exit alone is not the semantic oracle.
