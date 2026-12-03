# Copied index-ordering frames

Can the index satisfy the query's requested field order? Each timed call copies a packed frame, tests the field names and directions, then frees the copy. The driver cycles through four decisions. A match returns forward (`1`), reversing every direction returns reverse (`2`), and a name mismatch at the first or last position returns no match (`0`). Time is reported per **decision**. [Case definitions](case.toml) · [Decision driver](workload.cpp)

| Selector | Fields | Input at the start of the timed call |
| --- | ---: | --- |
| `defradb-ordering-two` | 2 | Packed words |
| `defradb-ordering-sixteen` | 16 | Packed words |
| `defradb-ordering-pack-sixteen` | 16 | Field names and directions. The common C++ caller interns names and constructs the word vector on every call. |

To measure the cost of packing at fixed width, run both 16-field cases from the repository root using the [suite](../../../../README.md).

```sh
./benchmarks/bench check 'defradb-ordering-*'
./benchmarks/bench run defradb-ordering-sixteen defradb-ordering-pack-sixteen
```

Before timing, the driver checks both representations, mixed directions and malformed frames. A valid no-match decision writes `0`. Refusal leaves the decision slot untouched. Both outcomes preserve the caller's frame.

The [original planner pilot](../../../../../core/bench/defradb-ordering/harness.rs) defines the word layout. The [Linux packing study](../../../../../core/bench/defradb-ordering/integration/README.md) measures a Rust caller that interns names with a `HashMap`. The [direct Rust helper](../../../../../core/bench/defradb-ordering/integration/direct/README.md) has its own integration results.
