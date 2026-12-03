# Shared borrow lowering

Core now proves that a big-endian header reader only needs bytes 5 and 6 of an eight-byte field, even when the word is observed through a shared reference or passed to a checked helper. Both revisions require all eight bytes to be in bounds before publishing the result. Apple Clang 21 at `-O2` changed the M5 load from `ldr x` to `ldurh w`. For an x86-64 macOS target it changed `movq` to `movzwl`. A lookup returning either of two record fields still loaded the full word and produced identical M5 instructions. [Source workloads](../../../core/tests/integration/checked_optimizer/accesses.vive)

## Runtime on Apple M5 Max

The header clock alternated the two compiled exports over the same 4 KiB range of starting offsets. Each arm made one million calls per block and checked a checksum against an independent calculation. Across 32 paired blocks, the medians were **1.169 ns/call before and 1.054 ns/call after**. The median paired after/before ratio was 0.907 with a 95% sign-test interval of 0.883–0.986. [Clock](header_clock.c) · [Raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-04-borrow-lowering/samples.json.gz)

The maintained B-tree suite used Apple Clang 21 at `-O3 -mcpu=native`, rustc 1.96, 24 paired blocks per seed and a 4 ms target. Each arm executed the complete lifecycle and checked its result. The ratios compare the new Vive executable with the previous Vive executable. The samples also contain the Clang C++ and Rust arms. [B-tree cases](../../cases/stdlib/ordered/std_btree_bulk/case.toml)

| Runtime after / before | Seed 13, median [95% interval] | Seed 59, median [95% interval] |
| --- | --- | --- |
| Split at midpoint | 0.961 [0.951, 0.993] | 0.954 [0.894, 0.967] |
| Append equal keys | 0.949 [0.932, 0.963] | 0.985 [0.966, 0.994] |

## Compile time

Both compiler images used Lean 4.19.0 on macOS 26.7.2, with the same input and standard library. Each observation starts a fresh process. The export clock ends when Vive finishes writing C. Each command was warmed once before 24 rounds with alternating arm order. Table entries are milliseconds. The last column is the median difference within a pair. [Raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-04-borrow-lowering/samples.json.gz)

| Input | Command | Before | After | Paired change [95% interval] |
| --- | --- | ---: | ---: | --- |
| Checked optimizer fixtures | check | 13.67 | 13.70 | −0.04 [−1.40, +0.97] |
| Borrowed header | export | 14.63 | 14.43 | −0.14 [−1.25, +0.57] |
| B-tree bulk | check | 33.46 | 35.35 | +2.27 [+1.09, +2.92] |
| B-tree bulk | export | 49.22 | 52.61 | +2.96 [+1.92, +4.56] |
| PNG row | check | 15.09 | 15.71 | +0.24 [−0.64, +1.74] |
| PNG row | export | 18.94 | 18.09 | −0.67 [−1.15, −0.32] |

## Replay

Build `vive` and `nativeC` with the same toolchain at `1b94243e4` and `3599b2de7`. Use the fixture and standard library from `3599b2de7` for both arms. Set `BEFORE` and `AFTER` to the two checkouts and run from the latter.

```sh
export VIVE_STDLIB="$AFTER/core/std"
fixture=core/tests/integration/checked_optimizer/accesses.vive
work=$(mktemp -d)
"$BEFORE/core/.lake/build/bin/nativeC" export "$fixture" borrowed_header vive_before > "$work/before.c"
"$AFTER/core/.lake/build/bin/nativeC" export "$fixture" borrowed_header vive_after > "$work/after.c"
clang -O2 -std=c11 -I core/runtime "$work/before.c" "$work/after.c" \
  benchmarks/results/2026-11-04-borrow-lowering/header_clock.c -o "$work/header"
"$work/header"
for seed in 13 59; do
  ./benchmarks/bench run btree-split-midpoint btree-append-equal \
    --before "$BEFORE" --after "$AFTER" --blocks 24 --sample-ms 4 --seed "$seed"
done
```

For the compiler clock, run `vive check FILE` and `nativeC export FILE PROCEDURE vive_probe`, discarding standard output. The three inputs and entries are [borrowed_header](../../../core/tests/integration/checked_optimizer/accesses.vive), [lifecycle](../../cases/stdlib/ordered/std_btree_bulk/lifecycle.vive) and [png_encode_row](https://github.com/vive-code-lang/vive/blob/3599b2de763b4cc3128f89cf1895a9ef890e9344/ports/ffmpeg/png_encode.vive).
