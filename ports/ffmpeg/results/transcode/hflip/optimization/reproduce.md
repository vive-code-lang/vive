# Row code generation and replay

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../../../../core/runtime/README.md)

The two ordinary Vive controls use the release compiler's existing checked byte windows and packed reads and writes. The bounded source passes the input and output as equally sized windows. For RGB it calculates the last legal three-byte starting offset once. The loop condition `at <= last` then proves that both `at` and `last - at` are safe. U8 uses `length - 1 - at`. The published row had independent source and destination counters. LLVM retained a possible early refusal after earlier pixels had been written. A simple scalar rewrite over the original broad views retained that early exit. [Bounded source](bounded.vive) · [Old row](https://github.com/vive-code-lang/vive/blob/abffd1d6fa7d217657169c0d8a30acccc1e43e0b/ports/ffmpeg/hflip.vive)

On Apple Clang 21 the resulting RGB inner loop has one loop-continuation branch and no per-pixel refusal branch. The independent C control also uses a scalar three-byte copy. For U8 both emit paired 128-bit loads, `rev64.16b` and `ext.16b`, with 64 bytes per loop iteration.

```asm
ldurh  w10, [x9, #-2]
ldrb   w11, [x9], #-3
add    x12, x2, x4
strh   w10, [x12]
strb   w11, [x12, #2]
add    x4, x4, #3
cmp    x4, x8
b.ls   LBB1_7
```

The four-pixel source reads overlapping 64-bit words from bytes 0–7 and 4–11 of a twelve-byte window. It writes the reversed RGB triples as one 64-bit and one 32-bit word. Its M5 hot loop uses scalar `extr` and `bfi` instructions. The twelve-byte window makes both wide loads safe even when the group ends at a protected page. [Packed-four source](packed4.vive)

The reverse map takes an input layout, an output layout and a normal word transform. In the measured backend, `CByteMap.byteMapBody` emitted the extent checks, nonaliasing pointers and counted C loop in place of the reference loop. That C loop read element `count - 1 - i`, called the compiled mapper and wrote element `i`. The vector instructions reported below came from Clang compiling this generated C. The identity mapper in this workload preserves the three RGB bytes and leaves no data-dependent failure inside the optimized loop. M5 emits `ld3.16b`, lane reversals and `st3.16b` on groups of 16 RGB pixels. The Xeon compiler reported 32 elements per vector iteration. The 18-line application uses the ordinary library identity mapper. [Integrated reverse-map row](https://github.com/vive-code-lang/vive/blob/c56d857e867ddf70d6eb23678b0544372bf99bb4/ports/ffmpeg/hflip.vive) · [Generic compiler change](https://github.com/vive-code-lang/vive/commit/31769c3efd6e0a78b51ccdb002dc48a0abd6c404)

## Reproduce the controls

Start from the pinned stock and checked FFmpeg libraries and published public/diagnostic binaries in the [original release layout](../README.md#replay). Run the commands below from the repository root. Set `new_native` to the integrated historical nativeC at `31769c3efd6e0a78b51ccdb002dc48a0abd6c404` for the reverse-map arm. The compiler at `fc13a806` compiles the reference loop through the ordinary emitter and will produce a different comparison. Export the original and source controls with the original compiler at `3859745a7f5d4e7df23629f502516a61c447a75a`.

```sh
exp=ports/ffmpeg/results/transcode/hflip/optimization
work=.research-cache/ffmpeg/hflip-optimization-replay
ref=.research-cache/ffmpeg/vive-media-windows-builtin
fixtures=.research-cache/ffmpeg/hflip-bench-fixtures
original=.research-cache/ffmpeg/releases/abffd1d6fa7d217657169c0d8a30acccc1e43e0b
core=.research-cache/ffmpeg/releases/3859745a7f5d4e7df23629f502516a61c447a75a/core
python3 "$exp/build_controls.py" --out "$work" --ordinary-native "$core/.lake/build/bin/nativeC" \
    --reverse-native "$new_native" --reverse-source ports/ffmpeg/hflip.vive --all-profiles
python3 ports/ffmpeg/authoring/transcode/hflip_bench.py --prepare --fixtures "$fixtures"
```

The relinker reuses the release's stock configuration and all 36 other objects. The two ordinary programs and the independent C source stay fixed. Only the reverse-map program uses the new compiler. To inspect the generated assembly or vectorization remarks, compile the selected row C with the same Apple flags.

```sh
cc -O3 -std=c11 -fPIC -I "$core/runtime" -S "$work/ordinary.c" -o "$work/ordinary.s" \
    -Rpass=loop-vectorize -Rpass-analysis=loop-vectorize -Rpass-missed=loop-vectorize
python3 "$exp/row_cohort.py" --out "$work/rows" --prepare "$work/published.c" "$work/independent.c" \
    "$work/ordinary.c" "$work/packed4.c" "$work/reverse.c" "$exp/../bench_row.c" \
    --runtime "$core/runtime" --verify
python3 "$exp/row_cohort.py" --out "$work/rows" --measure
```

On the Xeon use `--cc clang-18 --march x86-64-v3` for the row build and prefix the measurement command with `taskset -c 42`. The runner reads its candidate declarations from the same direct driver, renames the row symbol per arm and calls them in one shared process. It checks complete pixels and guard bytes outside the timer and records the result sample and elapsed nanoseconds for every observation.

For registered correctness, run the original checker in both normal and sanitizer modes on the three candidates. The sanitizer flag covers the checked rows and client, with the same release FFmpeg libraries. For the complete command timings the stock arm uses FFmpeg's registered hflip filter and each other arm uses its respective public Vive CLI.

```sh
for arm in ordinary packed4 reverse; do
    python3 "$original/ports/ffmpeg/transcode/hflip_check.py" --stock-build "$ref/stock" --ffmpeg-build "$ref/vive" \
        --public "$work/$arm/public/vive-ffmpeg" --diagnostic "$work/$arm/diagnostic/vive-ffmpeg" \
        --source-revision abffd1d6fa7d217657169c0d8a30acccc1e43e0b --report "$work/$arm/registered.json"
    python3 "$original/ports/ffmpeg/transcode/hflip_check.py" --stock-build "$ref/stock" --ffmpeg-build "$ref/vive" \
        --public "$work/$arm/public-sanitized/vive-ffmpeg" --diagnostic "$work/$arm/diagnostic-sanitized/vive-ffmpeg" \
        --source-revision abffd1d6fa7d217657169c0d8a30acccc1e43e0b --sanitize --report "$work/$arm/sanitized.json"
done
python3 "$exp/commands.py" --stock "$ref/stock/ffmpeg" --c "$work/independent/public/vive-ffmpeg" \
    --published "$original/public/vive-ffmpeg" --bound "$work/ordinary/public/vive-ffmpeg" \
    --packed4 "$work/packed4/public/vive-ffmpeg" --generic "$work/reverse/public/vive-ffmpeg" \
    --fixtures "$fixtures" --out "$work/commands" --measure
```
