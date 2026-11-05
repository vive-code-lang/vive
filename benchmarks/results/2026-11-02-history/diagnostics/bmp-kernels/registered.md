# Two checked exports in the registered BMP encoder

Two independently built FFmpeg 8.1.1 SDKs ran the same R24 encoder with only two provider objects replaced. The parser, decoder and encoder translation units stayed fixed. Twelve of the fourteen archive members were compared byte-for-byte across all arms. The replaced members implement palette serialization and padded-row copying. The historical external registration, both frozen Core compilers and three interventions were rebuilt at Clang 18.1.3’s original C11/O3/PIC provider settings.

Each arm must encode the original frame tapes byte-for-byte like stock FFmpeg before the registered AVCodec clock runs. The PAL8 inputs use 8,192 resident encodes per process and the 641×361 BGR24 input uses 192. Two eight-round windows per Git and release SDK yielded 1,152 timed processes. The ranges below span the median paired ratios from those four source/window combinations.

| Original frame input | Post / pre | Word load + store / post | Bulk copy / post | Both / post |
| --- | --- | --- | --- | --- |
| RLE4-derived PAL8, 127×64 | 1.305–1.319× | 0.886–0.914× | 0.750–0.764× | 0.632–0.640× |
| RLE8-derived PAL8, 127×64 | 1.304–1.333× | 0.881–0.911× | 0.739–0.784× | 0.630–0.645× |
| BGR24, 641×361 | 1.293–1.410× | 0.989–1.025× | 0.727–0.751× | 0.739–0.788× |

The PAL8 inputs exercise both replacements. The BGR24 input exercises the row path with no 256-word palette. Relative times depend on the packet allocator, active row width and the other registered encoder work. The stock and original 918b encoder products remain separately named. [Complete paired records](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/bmp-kernels/registered.json.gz) · [Native interventions](README.md) · [Original registered jobs](../../../../studies/ffmpeg/reservation_products/images/bmp/README.md)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py build bmp --jobs 8
./benchmarks/bench check 'bmp-*' --before /path/to/pre-unification --after /path/to/post-unification --out /tmp/vive-bmp-native
python3 benchmarks/results/2026-11-02-history/diagnostics/bmp-kernels/registered.py \
  --built /tmp/vive-bmp-native --output /tmp/vive-bmp-registered --cpu 8
```

The default clocks the RLE4-derived PAL8 input on the Git SDK. Add `--full --windows 2 --rounds 8` to reproduce all original frame shapes and both source distributions. Every cohort runs the existing registered FFmpeg benchmark. The saved receipt names the actual compiler or source intervention for each participant.
