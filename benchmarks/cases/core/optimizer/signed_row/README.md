# Signed integer rows

Does loop lowering save at least 5% on a long signed conversion row
without adding 5% to a short call? The [caller](row.vive) reads
little-endian 32-bit integers, sign-extends each to a word and calls the
standard checked binary32 conversion. The [short and long shapes](case.toml)
use 7 and 1,025 elements, so the long row also exercises a scalar tail.

To isolate the cost of store order, run `opt-i32-f32-aligned` and
`opt-i32-f32-unaligned`. Both convert 16,387 elements. The second
moves only the destination by three bytes. If it slows by more than
5% across seeds, inspect whether the compiler stores the high part
of each group first. On some CPUs that order makes successive unaligned
writes more expensive.

The [harness](workload.cpp) rotates seven synthetic inputs by the seed.
Each block uses the seed to move the starts of the short and long
rows in 16-byte steps within 128 bytes. The paired shapes use
64-byte steps before adding the destination offset. All providers
see the same offsets and spacing, independent of the allocator.
Independent expected bits cover zero, both signs, the signed endpoints
and ties rounding in opposite directions. Before timing, a truncated
input must refuse after writing the complete prefix. A complete input
must produce every expected byte. The C++ and Rust controls use host
casts. Compare in the default round-to-nearest environment. This case
does not compare floating-point status flags.

The warm clock includes one successful call and a checksum contribution
per row. Run from the repository root to compare normal lowering in
`before` with loop lowering disabled in `after`.

```sh
dir=$(mktemp -d)
./benchmarks/bench check 'opt-i32-f32-*' --before . --after-without loop-lowering --out "$dir/build"
for seed in 11 31; do
  ./benchmarks/bench run 'opt-i32-f32-*' --built "$dir/build" --seed "$seed" --blocks 24 --sample-ms 10 --out "$dir/$seed"
done
./benchmarks/bench compare "$dir/11/results.json" "$dir/31/results.json" --baseline before --minimum-effect 0.05
```
