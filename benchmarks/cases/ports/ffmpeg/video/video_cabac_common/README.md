# Archived H.264 CABAC and reference-picture probes

The scalar and four-block decoder use the archived ordinary Vive source. The only spelling change removes the retired `import storage` directive from `bins.vive` and `lists.vive`; the comparison framework supplies it to the compiler revision that requires it. The archived source pins are `64e5a9889:ports/ffmpeg/h264_cabac/{bins,residual,quad}.vive` and `90b5795e4:ports/ffmpeg/h264_cabac/lists.vive`.

The independent capture runs FFmpeg n8.1.1's original `ff_h264_init_cabac_states`, `ff_init_cabac_decoder`, `decode_cabac_residual_nondc`, `get_cabac` and `get_cabac_terminate`. Its xorshift-264 packets select 32 examples per case from QPs 20–33 and CABAC initialization IDs 0–2. The quad sample includes 12–36 significant coefficients per group, two field groups and eight wide-coefficient groups. The registered observer saw 2,125,712 nonzero coefficients, 4,730 field groups and 22,767 wide groups in 88,093 quads. States, scans, factors, nonzero caches, cursor and coefficient planes are prepared outside the timer. Each timed call decodes one macroblock flag, one block or four neighboring blocks. The archived quad receipt is `53e31974f:ports/ffmpeg/h264_cabac/quad-linux/timing.json`. [Native capture](capture.c)

The reference-list capture invokes the original `add_sorted` and `build_def_list`. Its B-picture ordering mix is 36 bracketed, four all-past, four all-future and four empty histories. The original observer saw 439, 48, 48 and 48 respectively. The separate default-list samples use native 16-slot long-term arrays and alternate occupied and empty frame/field references. The archived reference receipt is `90b5795e4:ports/ffmpeg/h264_cabac/reference-throughput/run.json`. [Reference capture](references.c)

From the repository root, use a configured stock FFmpeg [n8.1.1 source tree](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1) and its build directory to reproduce the captures. The examples below use the macOS linker. On Linux, replace `-Wl,-dead_strip` with `-Wl,--gc-sections`.

```sh
cc -O2 -ffunction-sections -fdata-sections -Wl,-dead_strip -I "$STOCK" -I "$FFMPEG_SOURCE" \
  benchmarks/cases/ports/ffmpeg/video/video_cabac_common/capture.c "$FFMPEG_SOURCE/libavcodec/cabac.c" -o "$OUT/cabac-capture"
"$OUT/cabac-capture" > "$OUT/cabac-capture.bin"
cc -O2 -ffunction-sections -fdata-sections -Wl,-dead_strip -I "$STOCK" -I "$FFMPEG_SOURCE" \
  benchmarks/cases/ports/ffmpeg/video/video_cabac_common/references.c -o "$OUT/cabac-references"
"$OUT/cabac-references" > "$OUT/references.bin"
```
