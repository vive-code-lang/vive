# Updating a wide row after reading its peer

Does [`UpdateSlot`](../../../../../core/std/acquire.vive) let the compiler
write back just a counter when the row also carries a large array? A 5%
reduction in time per update across seeds is worth pursuing. Check the two
generated update loops to see whether they copy the array.

The [synthetic caller](rows.vive) takes the table size at run time. Each
[measured call](case.toml) allocates and fills 16 rows, makes 64 passes in
key order, folds the counters into a digest and releases the table. The
clock includes the whole call, divided by 1,024 updates. The seed selects
one of 128 weight lanes. Each counter gains the current count and weight
of the row at `key ^ mask`, with wrapping arithmetic. Timed calls cycle
through the 15 nonzero masks that keep every peer in range.

A taken slot is vacant until the update finishes. Reading that same key
or an absent peer refuses without publishing a result. The [driver](workload.cpp)
also checks a missing final peer after earlier updates succeeded. Before
timing, it checks every valid mask by advancing independent pairs of scalar
sums. The [C++](baseline.cpp) and [Rust](baseline.rs) controls update the
heap-allocated rows in place and explicitly reject invalid peer keys.

The dense controls have no membership bitmap. For a table that
is always full, use `buffer.repeat` to initialize the rows together.
Check `peer != i` and edit `rows[i].count` directly. Use
`slots<Row>` when keys can be vacant or an item must leave the store.
This case measures the cost of the sparse representation even after
the compiler removes the array copy.

From the repository root, compare the ordinary compiler with a second
export that disables slot restoration. The [runner](../../../../README.md)
reports the disabled time divided by the ordinary time as `after/before`.

```sh
out=$(mktemp -d)
./benchmarks/bench check opt-slot-restore --before . --after . --after-without slot-restore --out "$out/check"
for seed in 1 43 258; do
  ./benchmarks/bench run opt-slot-restore --built "$out/check" --out "$out/run$seed" --seed "$seed"
done
```
