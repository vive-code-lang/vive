# G.711 through FFmpeg's registered codec

The original caller opens FFmpeg 8.1.1's mono μ-law or A-law encoder or decoder at 8 kHz. It preloads the input frames or packets, warms one complete corpus, then clocks the AVCodec send/receive calls inside the same process. The corpus contains 327,680 samples, covers the complete signed-16 domain in a nonmonotone order and cycles through every encoded byte. Each treatment runs all eight combinations of direction, law and 160- or 4,096-sample packets. The clock excludes corpus construction, opening the codec, the warm pass, verification writes, final flush and process startup. [Original C caller](https://github.com/vive-code-lang/vive/blob/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/codec_bench.c) · [Original schedule](https://github.com/vive-code-lang/vive/blob/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/codec_bench.py)

The three original treatments are arithmetic at `67e0ba03`, checked lookup tables at `03f6e1a1`, and a checked map source at `63f497a4`. The map's historical compiler emitted its own C loop, bypassing the ordinary checked body. The additional `checked-map` control issues the same map source at `fc13a806`, the first corrected compiler. Each paired ratio uses stock AVCodec time for the same law, packet size and direction. The raw/WAVE command study has its own process clock. [Original measurements](https://github.com/vive-code-lang/vive/blob/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/results/README.md) · [Map correction](https://github.com/vive-code-lang/vive/commit/fc13a806f2e139e56b1dc24483f4a70fee47eedb)

The two fresh M5 and Linux seeds, accepted AVCodec time and separate profile counts are recorded with the raw observations. [Paired measurements](MEASUREMENTS.md)

The short selector keeps the full input and all eight cells, using two balanced blocks and one timed corpus pass. The original used 16 balanced blocks and 16 passes. Before timing, both programs write each complete output. The receiver checks every sample against independent G.711 expansion and FFmpeg's 14-bit encoder decision thresholds. Both programs check the returned sample count per packet and require EOF after draining.

```sh
./benchmarks/bench study ffmpeg-g711-avcodec-original-blocks
./benchmarks/bench study ffmpeg-g711-avcodec-arithmetic --cache /tmp/g711
./benchmarks/bench study ffmpeg-g711-avcodec-table --cache /tmp/g711
./benchmarks/bench study ffmpeg-g711-avcodec-map --cache /tmp/g711
./benchmarks/bench study ffmpeg-g711-avcodec-checked-map --cache /tmp/g711
./benchmarks/bench study ffmpeg-g711-avcodec-map --cache /tmp/g711 \
  --blocks 16 --cycles 16 --seed 711 --artifacts /tmp/g711-map-full
```

The first product run stages its public Core and FFmpeg sources, builds Lean 4.19's `nativeC`, exports four codec workers and links the original caller to libavcodec and libavutil. With the original M5 cache, `python3 benchmarks/studies/ffmpeg/g711_codec/build.py --original-m5-cache PATH --cache /tmp/g711` selects the retained resident executables and verifies that all three stock copies are identical. A preloaded codeload archive for FFmpeg commit `239f2c73` can be supplied with `--archive PATH`. For a Linux clock, `--cpu N --idle-sibling` pins the child to one logical CPU and records every paired attempt, admitting pairs with zero busy ticks on its physical sibling. The original Apple M5 Max comparison used one codec thread. The three retained stock M5 programs are byte-identical.

The macOS profile selector samples stock and checked arithmetic μ-law decoding with 4,096-sample packets. Each process runs the complete verified input, and Apple’s `sample` records its main-thread samples and top leaf symbol for one second. Pass `--all-profiles` to collect the original eight samples across arithmetic and lookup-table encoding and decoding. `--artifacts DIR` retains each text profile. The paired clock selectors measure elapsed time separately.

```sh
./benchmarks/bench study ffmpeg-g711-avcodec-pc-samples --cache /tmp/g711 \
  --artifacts /tmp/g711-macos-samples
./benchmarks/bench study ffmpeg-g711-avcodec-pc-samples --cache /tmp/g711 \
  --all-profiles --artifacts /tmp/g711-macos-all
```

On the Apple M5 Max, the two-profile command took 6.0 s and verified 655,360 decoded bytes per actor. The eight-profile command took 24.0 s. These times include the sampler's startup and collection windows. [Sample counts and output sizes](evidence/m5-pc-scopes.json.gz)

The archival selector reconstructs 24 paired medians, interquartile ranges and rates from the 768 stored timing rows. Its original Apple M5 Max 4,096-sample medians were as follows. [Arithmetic rows](https://github.com/vive-code-lang/vive/tree/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/results/mac-codec-original) · [Table rows](https://github.com/vive-code-lang/vive/tree/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/results/mac-codec-tabulated) · [Historical map rows](https://github.com/vive-code-lang/vive/tree/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/results/mac-codec-map)

| Original treatment / stock | μ-law encode | A-law encode | μ-law decode | A-law decode |
|---|---:|---:|---:|---:|
| Arithmetic | 7.387× | 7.464× | 2.728× | 3.151× |
| Lookup table | 2.315× | 2.300× | 1.261× | 1.272× |
| Historical map | 0.989× | 0.992× | 1.000× | 1.017× |

The FFmpeg adapter and patch context retain upstream licensing. Each source build stages the corresponding license texts with the pinned inputs. [FFmpeg license notices](../../../../ports/ffmpeg/upstream/licenses)
