# FFmpeg monochrome resize padding

The original registered geometry client compares every output byte, including the seven spare bits in the last byte of a 17-pixel monochrome row. On the Xeon 8573C, FFmpeg 8.1.1 and checked Vive agree on all 153 pixels of the 32×11 to 17×9 nearest-neighbor frame. Native FFmpeg and Vive differ in the final byte of each of its nine rows. For MONOW, the first row ends in `4e b8 f5` in both stock paths and `4e b8 d5` in Vive. Both shipping Core revisions produce the same result. [Complete source, output bytes and outcomes](qualification-linux.json)

The checked row fills spare bits by dithering neutral luma at the destination coordinates. FFmpeg's `yuv2monowhite_1_c` packs eight luma values at a time, so the final pack reads lanes 16 through 23. Lane 16 is the last visible pixel. On the original first row, native dispatch supplies `0, 0, 0, 0, 16384, 16384, 16384, 16384`, while scalar dispatch supplies `0, 16384, 16384, 16384, 16384, 16384, 16384, 16384`. Replacing only lane 18 for this one packer call flips only wire byte 2 from `f5` to `d5`. The reverse change flips only that byte from `d5` to `f5`. The probe restores the lane on return. [Vive row](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/ports/ffmpeg/swscale/resize.vive#L69-L114) · [FFmpeg packer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswscale/output.c#L780-L824)

Seven independent initializations, both monochrome formats, widths 16/17/24, both CPU dispatches and the two checked issuers give 168 complete frames. All 168 FFmpeg CLI and AVFrame wire outputs agree. All 112 byte-aligned checked comparisons pass. At width 17, all 28 scalar wire comparisons pass and all 28 native wire comparisons fail, while every visible pixel agrees. A second input set produced the same disposition. The fresh public-source runner reproduced all 168 canonical observations. [Per-frame observations and interventions](measurements-linux.json.gz)

```sh
./benchmarks/bench study ffmpeg-swscale-monochrome-wire -- \
  --stock-build "$FFMPEG_SDK" --ffmpeg "$FFMPEG_RAWVIDEO" \
  --before-core "$PRE_CORE" --after-core "$POST_CORE" \
  --roles before after --full --lanes --out /tmp/swscale-wire.json
```

The short default uses one 17-pixel MONOW frame, one initialization and the post compiler. Both modes use the original full-byte AVFrame comparator before launching its clock. The stock-scalar control links a constructor that calls `av_force_cpu_flags(0)` and selects `-cpuflags 0` in its matching CLI oracle. The optional debugger intervention uses the unstripped Linux x86-64 FFmpeg packer.

The native width-17 registrations stopped before timing. The four accepted scalar MONOW/MONOB and before/after crossings returned 72 positive arm observations. In the post MONOW crossing, the six-block medians were 235.7 ns per checked call and 1,126.7 ns per reused stock call, with eight calls per block. The paired checked/reused-stock median was 0.209. [Registered clocks](qualification-linux.json)

The seven ordinary M5 swscale commands returned 106 verified frame records and 1,950 timed arm rows, with eight calls in each of six blocks. Two selectors use the same 27 resize frames. The commands took 1.325–3.930 seconds each with the existing Core and FFmpeg products. They used the 8.1.1 rawvideo CLI from the img2dec build and a separate 8.1.1 static SDK for the registered clients. [M5 ordinary commands and observations](ordinary-m5.json.gz)

The native monochrome padding requirement is tracked in [#272](https://github.com/vive-code-lang/vive/issues/272).

The original gray filters have a separate visible-pixel comparison under native, scalar and accurate-rounding FFmpeg dispatch. [Grayscale results and recipe](GRAY.md)
