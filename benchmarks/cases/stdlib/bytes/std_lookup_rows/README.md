# Byte tables shared across rows

A palette decoder replaces each byte index with a table cell. How much does
[byte_lookup_rows](../../../../../core/std/README.md) spend on each row when
it can reuse the same table? Compare the three layouts at a fixed cell width.
A repeatable 5% change in time per cell across seeds warrants checking the
generated row loop.

Each [case](case.toml) looks up 4,096 seeded indices in a 256-entry table of
one- or two-byte cells. For a given seed and width, the active input and the
packed output are identical across layouts.

| Layout | Rows | Indices per row | Source pitch in bytes |
| --- | ---: | ---: | ---: |
| `wide` | 1 | 4,096 | 4,096 |
| `rows` | 256 | 16 | 16 |
| `padded` | 256 | 16 | 21 |

Adjacent rows can be processed together. Padded rows require skipping five
bytes between rows. The `-native` cases select the native provider, which
can keep table entries in registers on supported machines. The C++ and Rust
controls use indexed copies with the same byte layout in both builds.

The [driver](workload.cpp) builds an expected byte string from the original
indices, ignoring the padding. It checks the complete result and both ends
of an unaligned destination. A short source writes nothing. A short
destination preserves earlier rows. A missing table cell preserves the
prefix up to the first occurrence of that index.

The timer covers one successful grid lookup per call and adds one output
byte to a checksum. The unit is a single output cell. Run from the repository
root with the [suite toolchain](../../../../README.md#time-one-operation).

```sh
out=$(mktemp -d)
./benchmarks/bench check 'lookup-u*' --out "$out/build"
for seed in 101 202; do
  ./benchmarks/bench run 'lookup-u*' --built "$out/build" --seed "$seed" --out "$out/$seed"
done
./benchmarks/bench compare "$out/101/results.json" "$out/202/results.json" --baseline cpp --minimum-effect 0.05
```
