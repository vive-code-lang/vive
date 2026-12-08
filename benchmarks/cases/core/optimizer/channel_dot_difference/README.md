# Arithmetic on wide records

Does grouping eight binary64 fields by column save time without
spilling the intermediate vectors to the stack? Compare time per
record on both working sets. Investigate a repeatable 5% change in
either size. Inspect the shuffles and stack accesses in the native loop.

The [procedure](../../../../../core/tests/integration/typed_lanes/channels.vive)
reads 64 bytes per record and writes one binary64 result. The input
and output occupy about 27 KiB or 216 KiB. Both use unaligned addresses
and end with a partial group. Changing the seed varies the address
offsets and data. A seeded integer oracle checks all results. One
additional input distinguishes separate rounding from a fused product
and sum. A missing input byte must leave the last output untouched.

The C++ and Rust controls use the default floating-point environment.
The timer covers a successful call on reused buffers and the checksum.

```sh
d=$(mktemp -d)
./benchmarks/bench check 'opt-record-dot-*' --before . --after-without loop-lowering --out "$d/build"
./benchmarks/bench run 'opt-record-dot-*' --built "$d/build" --seed 41 --out "$d/timing"
```
