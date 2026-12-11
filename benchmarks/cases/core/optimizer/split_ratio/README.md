# Two outputs from a floating-point row

Does loop lowering save at least 5% on a long row without costing 5% on a
short one? A call to [split_ratio](../../../../../core/tests/integration/typed_lanes/channels.vive)
divides 7 or 769 pairs of little-endian binary64 values. Each iteration
writes the quotient and captures the numerator's high 32 bits in big-endian
order. The second stream starts one byte beyond the first. The short row
fits below a 16-lane group and the long row ends with one scalar element.

The [harness](workload.cpp) generates finite numerators and nonzero divisors
from the seed. The seed also fixes each row's placement within 128 bytes
so every provider sees the same cache-line offsets and spacing.
Before timing, it checks every output byte and the gap. It also
checks that a missing final byte refuses after the last quotient is stored.
[Integration cases](../../../../../core/tests/integration/typed_lanes/map_arithmetic.py)
also cover overlapping streams. The C++ and Rust controls use ordinary host
division in the default floating-point environment. The warm clock includes
one successful ABI call and a checksum contribution per [row](case.toml).

Run from the repository root. The `before` arm uses normal lowering and
`after` disables loop lowering in the same compiler.

```sh
dir=$(mktemp -d)
./benchmarks/bench check 'opt-split-ratio-*' --before . --after-without loop-lowering --out "$dir/build"
for seed in 11 31; do
  ./benchmarks/bench run 'opt-split-ratio-*' --built "$dir/build" --seed "$seed" --blocks 24 --sample-ms 10 --out "$dir/$seed"
done
./benchmarks/bench compare "$dir/11/results.json" "$dir/31/results.json" --baseline before --minimum-effect 0.05
```
