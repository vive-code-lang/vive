# Registered BMP parsing, decoding and encoding

This study clocks FFmpeg's BMP parser, decoder and encoder. The resident client times parser or AVCodec calls. The file and pipe clients measure a complete FFprobe or FFmpeg process, including opening the input and writing every CSV row, pixel or encoded packet.

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build bmp --jobs 8
./benchmarks/bench study ffmpeg-port-bmp
./benchmarks/bench study ffmpeg-port-bmp -- --job official-r24-rle4-encode-resident --rounds 8
./benchmarks/bench study ffmpeg-port-bmp -- --all-jobs --artifacts /tmp/vive-bmp-clocks
```

Preparation uses Linux, Clang, GNU Make, zlib and Lean 4.19.0. Use `--tool lake=/path/to/lake` to select Lean. The original Vive programs reconstruct from public revisions `b5df8260c` and `80025b367`. The builder fetches the FFmpeg n8.1.1 Git and release archives and four named FATE inputs. Each input in the pinned public corpus snapshot matched the original FATE bytes. That snapshot stores the three BMP streams under filenames ending in .jpeg. For an offline build, supply `--archive PATH`, `--tool official-archive=PATH` and `--tool samples=DIR`. Put `bmp/numbers.bmp`, `bmp/testcompress4.bmp`, `bmp/testcompress8.bmp` and `png1/lena-rgb24.png` beneath that directory. Builds and studies share `VIVE_FFMPEG_CACHE` or the primary checkout’s `.research-cache/ffmpeg`. [FFmpeg BMP FATE inputs](https://fate-suite.ffmpeg.org/bmp/) · [FFmpeg PNG FATE inputs](https://fate-suite.ffmpeg.org/png1/)

R23 covers the four-image numbers parser tape, RLE4 and RLE8 PAL8 frames, a 641×361 BGR24 image and a 1920×1080 BGRA image. RLE4 and RLE8 name the source images. The encode jobs consume their decoded PAL8 frames and produce ordinary 8-bit BMP packets. Stock FFmpeg, an externally linked checked provider and a caller-local checked provider run the same input. R24 measures three encoder inputs with stock, the original caller-local source, the 256-word palette map and the map with padded-row copying. The original R23 study retained 198 groups for 33 jobs. R24 retained 216 for nine encoder jobs. The bounded receiver runs those jobs on both FFmpeg source distributions. Its three default jobs exercise a real parser pipe, resident RLE4 decode and resident PAL8 encode. They took 0.43 seconds together on the qualified Xeon. All 84 jobs took 14.49 seconds with three rounds.

The 127×64 PAL8 encoder serializes all 256 native palette words, including unused entries, to little-endian BGR0. The BGR24 image has 1,923 active bytes and one zero padding byte per wire row. Two native cases isolate these operations and check complete outputs and refused inputs. The palette case checks both byte orders. The row case checks split and reverse source views.

```sh
./benchmarks/bench check 'bmp-*' --before /path/to/pre-unification --after /path/to/post-unification --out /tmp/vive-bmp-native
./benchmarks/bench run 'bmp-*' --built /tmp/vive-bmp-native
./benchmarks/bench study ffmpeg-bmp-registered-callbacks
./benchmarks/bench study ffmpeg-bmp-encoder-helper-instructions
```

The callback studies count guest instructions inside the selected registered callbacks and preserve callbacks that the original workload never entered. The clock reports expose elapsed time, child CPU, peak RSS, work units and complete qualification output bytes. Pass `--cpu N` for a pinned Linux replay or `--artifacts DIR` to keep inputs, per-round results and observable outputs. [Qualification](qualification.json) · [Clean public build](../../../../../results/2026-11-02-history/evidence/ffmpeg/bmp-aura2-public-build.json) · [Registered clocks](measurements.tsv) · [Callback qualification](callback-qualification.json) · [Four-arm BMP diagnosis](../../../../../results/2026-11-02-history/diagnostics/bmp-kernels/README.md)

The public encoder now uses typed PAL8 maps and writes the exact BMP row padding. Its C export preserves complete entries written before a short palette refuses. The frozen R24 study retains its own whole-palette preflight. [Public encoder qualification](../../../../../results/2026-11-06-bmp-encoder/README.md) · [Checked map lowering](https://github.com/vive-code-lang/vive/issues/227) · [Disjoint row copying](https://github.com/vive-code-lang/vive/issues/87)

The numbers parser and RLE8 decoder have separate resident clocks and original callback profiles. [Numbers parser](https://github.com/vive-code-lang/vive/issues/229) · [RLE8 decoder](https://github.com/vive-code-lang/vive/issues/230)

The original resident client and upstream patch context retain their FFmpeg license. The staged source includes the project notices and applicable FFmpeg license files. FATE inputs are fetched separately.
