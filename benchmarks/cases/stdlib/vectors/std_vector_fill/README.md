# Fill a vector of pairs

Does repeating a value in bulk save at least 10% on long spans? Check
whether it slows short spans or writes to the reserved tail by as much.
The [caller](fill.vive) paints 64 overlapping spans in a vector of
two-field samples. Each sample has two unsigned 32-bit components.
The [cases](case.toml) use 63, 1,009 or 8,179 pairs per span so a
store loop can have a partial block at the end.

Each timed call allocates a row twice the span length and initializes
it to `(1, 3)` so the row needs explicit writes even on a zeroed allocation.
`replace` fills an initialized range and keeps its suffix. `fresh`
truncates to the start of each span and fills the newly vacant tail.
Both use `vector_fill_reserved`. The [C++](baseline.cpp) and
[Rust](baseline.rs) controls use vector resize and range fill.
The clock includes one requested sample per span, disposal and a
checksum contribution. Times are per pair written by the 64 fills.

The [driver](workload.cpp) builds synthetic positions and values from
the seed. Before timing it checks every returned sample against the
most recent span covering that position, or the initial pair if none did.
A final span past capacity or a read past the live end must refuse,
preserving earlier results and leaving the last output untouched.

Run these optional cases from the repository root.

```sh
dir=$(mktemp -d)
./benchmarks/bench check 'vector-fill-*' --out "$dir/build"
for seed in 13 47; do
  ./benchmarks/bench run 'vector-fill-*' --built "$dir/build" --seed "$seed" --out "$dir/$seed"
done
./benchmarks/bench compare "$dir/13/results.json" "$dir/47/results.json" --baseline cpp --minimum-effect 0.1
```

[Compare compilers](../../../../README.md#compare-alternatives) on the same
source with `--before` and `--after` at build time. Add `--compiler-stdlib`
to compare each compiler with its own library when both provide
`vector_fill_reserved`.
