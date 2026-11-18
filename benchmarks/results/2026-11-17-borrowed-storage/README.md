# Borrowed storage in FFmpeg

The Vorbis setup parser can scan a packet backwards and stop at a checked bit boundary. The ProRes pixel writer can borrow each signed-pitch output row and fill it with an ordinary loop. Both clients improved on the previous Vive port. The measurements below compare the previous and updated implementations on an Apple M5 Max with Apple Clang 21 and an Intel Xeon Platinum 8573C with Clang 18. [Library and usage](../../../core/std/primitives.md) · [Original port](https://github.com/vive-code-lang/vive/tree/88cc1c5e6cb38981171387a8d5882ec1b967cd5b/ports/ffmpeg)

## Runtime

| Operation | Unit and clock | M5 Max | Xeon |
| --- | --- | ---: | ---: |
| Vorbis mode setup | ns/header, thread CPU | 78.35 → 20.27 | 140.44 → 36.98 |
| ProRes 422 HQ decode | ms/frame, thread CPU | 5.80 → 5.17 | 12.16 → 8.89 |
| ProRes 4444 decode | ms/frame, thread CPU | 9.04 → 8.05 | 18.46 → 13.61 |
| ProRes RAW decode | ms/frame, thread CPU | 222.17 → 217.57 | 453.75 → 436.20 |
| 4 × 4 byte copy | ns/copy, wall | 10.30 → 5.84 | 16.92 → 10.83 |
| 8 × 8 byte copy | ns/copy, wall | 9.18 → 6.82 | 23.48 → 14.36 |
| 16 × 16 byte copy | ns/copy, wall | 11.16 → 10.74 | 27.76 → 21.32 |
| 1920 × 1080 byte copy, reversed source | µs/copy, wall | 39.30 → 39.45 | 148.44 → 148.07 |

**Vorbis** reads the setup header once per stream. The first cursor implementation walked padding one bit at a time and regressed on long zero tails. The final version skips up to 64 bits per step and reads each 41-bit mode once. A control implementing the same algorithm with a raw offset produced a byte-identical object on each host. The table reports 32 paired batches over 21 preloaded FATE headers. Each registered build passed 26 FATE cases, 49 stock media and API comparisons, and 13,114 independent setup cases including malformed packets. Forward cursor consumers in ProRes alpha and Matroska WavPack also matched registered stock checks on M5, including 114 WavPack comparisons. [Vorbis change](https://github.com/vive-code-lang/vive/commit/5d5f124c9) · [Forward readers](https://github.com/vive-code-lang/vive/commit/fa2d38b9c)

**ProRes** uses a bounded 128-byte coefficient view and a logical writable row for each output profile. The overlapping variant reads and writes each sample in order. Direct native and sanitizer runs exercised 17,294 layouts and refusals on each host. The registered decoder matched stock on 32 API histories, four retained MOVs, eight FATE MOVs, 19 RAW edges, and an 8192 × 3424 DJI packet. For timing, one decoder repeatedly processes one preloaded packet, switching just the DSP function table between paired samples. The table shows medians for seed 151. Seed 991 reverses link order. Across both seeds the HQ paired ratio was 0.890 on M5 and 0.732–0.733 on Xeon. The M5 RAW interval crossed parity. These are single-frame decode measurements. [Pixel writer](https://github.com/vive-code-lang/vive/commit/4bc0ea177)

**Row copies** exercise the library separately, including reversed and repeated rows, overlapping destination rows and unequal pitches. A direct indexed rewrite initially slowed the 16 × 16 M5 case by 34%. Giving Core an indexed window makes the footprint check loop-invariant. Pricing the bounded final transfer lets the optimizer select a bulk copy for short rows. The table pools 24 paired batches in each of two object link orders. The 16 × 16 paired ratios were 0.972 and 0.956 on M5, 0.709 and 0.864 on Xeon. The 1080p case was within 0.5% of parity. Standalone copy controls at tiny sizes vary with link order. [Copy implementation](../../../core/std/strided_copy.vive) · [Tail pricing](https://github.com/vive-code-lang/vive/commit/0f6a52068)

**Padded reads** have a separate real consumer in the identity and MSAD filters. For a short row, the vector prefix can read a full padded group while the scalar tail visits the logical samples. Processing contiguous byte differences and narrowing each difference to eight bits before summing let Clang optimize the reduction. Across 16 vector cases on each host, the median paired thread-time ratios ranged from 0.04 to 0.91 on M5 and 0.25 to 0.80 on Xeon. These isolated calls use 32 rows, a reversed second input, widths 7, 32, 113 and 1920, 8- and 16-bit samples, and 16- and 32-byte groups. Registered frame/metadata and allocation-failure traces matched stock on both hosts. [Filter change](https://github.com/vive-code-lang/vive/commit/9dee7e185)

## Compilation and iteration

| Vorbis operation, wall time | M5 Max | Xeon |
| --- | ---: | ---: |
| Vive export of three parser entries | 44.5 → 53.1 ms | 57.7 → 68.7 ms |
| Clang compilation of mode worker | 89.2 → 92.2 ms | 82.3 → 93.3 ms |
| Source edit through relink and three smoke tests | 5.16 → 5.30 s | 2.31 → 2.28 s |

Both sources used the compiler at `88cc1c5e6` for 30 alternating exports, ten Clang builds and four edit cycles. Adding an unused cursor import to the original accounted for most of the export delta. Rebuild times varied with concurrent load. The final lexical-cleanup spelling produced identical worker objects on both CPUs.

## Reproduce

The final plane, copy and filter measurements used the compiler at `2703b430840c`. The filter source is at `9dee7e185`. The archive contains the emitted workers, timing drivers, paired observations, native checks and registered comparisons. Run `make test-stdlib-storage` in the checkout for the 794 reference/native library cases. The indexed-window probe checks another 4,864 cases, including 4,237 refusals that preserve the entire backing region. [Private measurements](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/typed-storage-20261117.tar.gz)

```sh
repo=$PWD
python3 scripts/artifacts.py restore typed-storage-20261117 --from release
scratch=$(mktemp -d)
tar xf benchmarks/results/2026-11-17-borrowed-storage/observations.tar -C "$scratch"
(cd core && python3 "$scratch/rows/window_check.py")
(cd "$scratch/rows" && ln -s ../runtime runtime && bash run fresh && python3 summary fresh/result*.csv)
(cd "$scratch/padding" && clang -O2 -I ../runtime old.c new.c bench.c -o bench && ./bench)
bash "$scratch/vorbis/perf/replay.sh" "$repo/core" "$SAMPLES/vorbis" "$scratch/vorbis/fresh"
```

For the registered ProRes clock, set `STOCK` to a built FFmpeg 8.1.1 tree with static libraries and its source at `$STOCK/src`. Set `SAMPLES` to the FATE samples directory and `NATIVE` to the built Vive `nativeC`. The setup script extracts two classic packets and fetches the byte range for the DJI sample. It uses the same supporting decoder modules for both DSP implementations.

```sh
export STOCK SAMPLES NATIVE
mkdir -p "$scratch/prores/baseline"
git archive 88cc1c5e6 core/std | tar xf - -C "$scratch/prores/baseline"
ln -s "$scratch/runtime" "$scratch/prores/baseline/core/runtime"
ln -s "$scratch/runtime" "$scratch/prores/runtime"
(cd "$scratch/prores/registered" && bash -e setup.sh "$repo" && bash -e qualify.sh before && bash advance.sh pinned)
```
