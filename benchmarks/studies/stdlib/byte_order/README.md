# Byte comparison across common-prefix lengths

Use this study to test whether a change to [`byte_compare`](../../../../core/std/byte_order.vive) helps short keys, long common prefixes or both. Each arm exports the library source from its own checkout using its own `nativeC` and runtime headers. A change to either the compiler or the library can affect the result.

Build each checkout with `./dev build`. From the repository root, pass the two Core directories and a scratch directory to the [driver](run.py). It compiles both shared libraries with Clang at `-O3`. Use `--flag=-march=native` on x86-64 or `--flag=-mcpu=native` on Apple Silicon if you want to target the host. Add `--reference /path/to/earlier/core` for a third arm.

```sh
work=$(mktemp -d)
python3 benchmarks/studies/stdlib/byte_order/run.py \
  /path/to/before/core /path/to/after/core "$work" --seed 431
```

Read `keys-431.json` in the output directory. Within each length and mismatch position, every arm compares the same 64 pairs at randomized pointer offsets. For `equal` the entire key matches. The mixed-length corpus includes proper prefixes. Arm order is shuffled within each block, and the driver checks the batch digest against Python's byte ordering after the timer stops.

Each `ns_per_call` sample divides the elapsed time of one [native batch](batch.c), including its call from Python, by its comparison count. Pair samples by block index and inspect early and late mismatches separately. The 63-byte row is the original diagnostic input. Rows marked `fresh` show how the same change behaves at other lengths. Changing `--seed` generates a new corpus and arm order.
