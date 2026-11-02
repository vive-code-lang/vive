# Native and scalar grayscale rounding

On a Xeon Platinum 8573C, both checked issuers produce the same visible gray bytes as scalar FFmpeg 8.1.1 on the four original bilinear and bicubic frames. Native FFmpeg differs by one luma unit at four of 147 pixels for the 64×18 to 21×7 bilinear shrink and eleven for bicubic. The first differences are native 104 versus checked 105 at (3, 1) and native 131 versus checked 130 at (7, 0). The 32×4 to 16×4 bands agree under both dispatches. The M5 ordinary gray selectors passed their four frames on the recorded native FFmpeg build. [Complete Xeon frames, coordinates and dispatch profiles](grayscale-linux.json.gz) · [M5 ordinary commands](ordinary-m5.json.gz)

The unchanged registered client admitted four native small-frame calls and all eight scalar calls across the before and after Core issuers. Its four native large-frame calls refused the full-wire grade before timing. Independent AVFrames and the FFmpeg CLI produced identical stock bytes for each dispatch. Each of the four inputs also passed the scalar grade through the shipping source, the original checked filter and its five counted stages under both issuers, for 24 complete checked outputs. The counted path visited plan X, plan Y, intermediate allocation, horizontal filtering and vertical filtering once per frame. [Original gray stage observer](../../../../ports/ffmpeg/swscale/gray-horizontal/profile.py) · [Registered client](../../../../ports/ffmpeg/swscale/geometry_native.c)

Adding only `SWS_ACCURATE_RND` to native FFmpeg removed all 15 differences. Both issuers matched the four additional registered probes. A debugger repeated the flag change immediately before `sws_scale_frame` on the two larger after-issuer frames. The horizontal function remained `ff_hscale8to15_X4_avx2`. The default vertical dispatch entered `yuv2yuvX_avx2` and its MMXEXT remainder path at width 21, while the accurate run reached `yuv2planeX_8_c` without those two entries. FFmpeg's x86 dispatch enables the packed vertical path when accurate rounding is clear. [FFmpeg x86 dispatch](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswscale/x86/swscale.c#L498-L510) · [FFmpeg scalar output](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswscale/output.c#L468-L481)

Run the original four inputs with the unstripped static FFmpeg 8.1.1 SDK, its matching executable, and the two Core issuers. The default completed in 7.60 seconds on Xeon with prepared SDKs and fresh linked clients. The report contains the inputs, complete FFmpeg CLI and AVFrame bytes, checked bytes, coordinates, stage counts and registration outcomes.

```sh
./benchmarks/bench study ffmpeg-swscale-gray-wire -- \
  --stock-build "$FFMPEG_BUILD" --ffmpeg "$FFMPEG_BUILD/ffmpeg" \
  --before-core "$BEFORE_CORE" --after-core "$AFTER_CORE" \
  --out /tmp/swscale-gray.json
```

The source checkout needs the original filter revision `3bf5b82988fe535e2b82e7c0fe15fe324634d862` and the two issuer revisions `b5df8260c36f9208b1617c1a51c9fc84aace0bed` and `c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd`. Pass `--artifacts` with a fresh directory to keep all generated C, clients and frame files. The native rounding requirement is tracked in [#275](https://github.com/vive-code-lang/vive/issues/275). The earlier timing work measures the smaller equal-plan gray band and native kernel costs. [Gray plan cost #120](https://github.com/vive-code-lang/vive/issues/120) · [swscale native kernel cost #123](https://github.com/vive-code-lang/vive/issues/123)
