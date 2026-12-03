# QuickTime Animation decoding

With `--enable-libvive-qtrle`, FFmpeg 8.1.1 routes all eleven coded depths accepted by its QuickTime Animation decoder through checked Vive procedures. The enabled build excludes FFmpeg’s original pixel decoders. FFmpeg still selects the pixel format, allocates and retains AVFrames, reads palette side data and demuxes MOV. For a build that also substitutes the encoder, see the [encoder guide](qtrle_encode.md). [Indexed, RGB555 and ARGB decoder](../qtrle_depth.vive) · [RGB24 decoder](../qtrle.vive) · [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/qtrle.c)

| Coded depths | Display format | Run unit |
| --- | --- | --- |
| 1, 33 | PAL8 | 16 indices in two bytes. A skip/opcode pair can start a new row. |
| 2, 34 | PAL8 | 16 indices in four bytes |
| 4, 36 | PAL8 | 8 indices in four bytes |
| 8, 40 | PAL8 | 4 indices in four bytes |
| 16 | native-endian RGB555 | One big-endian wire word per pixel |
| 24 | RGB24 | One RGB triple per pixel |
| 32 | ARGB | Four bytes in alpha, red, green, blue order |

The indexed formats expand the most significant bits first. A final group can include pixels past the display width. Vive consumes that whole group and writes only its visible indices. FFmpeg copies the full 256-entry palette into the frame. A non-short packet can change just the palette, so the adapter acquires a writable frame for that case. A short duplicate retains its backing and existing palette.

## Packets and previous frames

A packet selects the whole image or a range of rows. The checked parser validates its declared chunk length, header, row and skip bounds, run lengths and payload before asking FFmpeg for a writable reference. It counts visible pixels to distinguish an unchanged frame, a partial update and a complete replacement. An initial partial or duplicate packet requires a preceding image. Once all selected rows finish, unused bytes can remain in the chunk. Padding may also follow the declared chunk. [Host adapter](qtrle_adapter.h)

FFmpeg’s `ff_reget_buffer` reuses an unshared backing or copies it when an earlier frame is held. The adapter supplies an extent bounded by the AVBuffer, absolute stride and row orientation. The checked paint pass preserves skipped pixels and row padding. Its companion standalone entry performs both passes before returning a frame classification. The ordinary checked source owns the run traversal, pixel unpacking and writes, including the endian conversion for RGB555. [Typed native declarations](qtrle_vive.h)

A truncated payload or run that crosses the logical row is refused before frame mutation. In every authored depth, stock FFmpeg published a prefix from the damaged packet. Vive returned `AVERROR_INVALIDDATA`. A subsequent duplicate shared the preceding valid backing, the following delta used its pixels and a later key replaced it. These checks held on positive and negative strides, with previous frame references held throughout. A separate FFmpeg allocation or frame-property failure can discard the decoder’s internal reference. [Stateful libavcodec test](qtrle_api.c)

## Reproduction

The qualification used FFmpeg 8.1.1 commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and Core compiler source `fc5d5d5307b5efda65744ae73528238c06740a34`, built with Lean 4.19.0 on arm64 macOS. Apple Clang 21.0.0 compiled the exported C. To select that compiler for a replay, pass its path as `--native-c` to the builder. The official samples directory contains the seven MOVs listed in FFmpeg’s QTRLE FATE rules. [Upstream FATE targets](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/qtrle.mak) · [Official movie directory](https://fate-suite.ffmpeg.org/qtrle/)

Complete the [shared source and compiler setup](README.md#prepare-the-source-and-compiler), then run the following from the Vive root. Set `SAMPLES` to the [FATE sample tree](fate/README.md#add-the-official-samples) containing `qtrle/`. The first checker exercises RGB24 and the second tests all coded depths. For the generated cases alone, omit `--samples`.

```sh
OUT=.research-cache/ffmpeg/qtrle-depth
python3 ports/ffmpeg/upstream/qtrle_build.py --out "$OUT"
python3 ports/ffmpeg/qtrle_check.py --out "$OUT" --sanitize --samples "$SAMPLES"
python3 ports/ffmpeg/qtrle_depth_check.py --stock "$OUT/stock" --vive "$OUT/vive" --sanitize --samples "$SAMPLES" --report "$OUT/depths.json"
```

All seven upstream FATE targets passed on stock and checked FFmpeg. The 424 decoded frames matched across 101,433,344 bytes of native-format output, including indices and palettes. Substituting refusing planning callbacks made all seven MOV decodes exit with an error and zero bytes of video. The aliases 33/34/36/40 were exercised through the registered libavcodec API. On the little-endian qualification host, a separate direct test compared the RGB555 output for both endian choices. [All-depth checker](../qtrle_depth_check.py) · [All-depth results](../results/qtrle/depths.json)

The all-depth suite ran 1,355 checked calls against authored pixel values, including partial final groups, both stride directions, signed repeat length −128 and 127-group literals. A separately compiled ASan/UBSan client ran 5,858 exact-allocation packets against the added depths. Both registered decoders also rejected all nine sampled unsupported depths. [Sanitizer client](qtrle_depth_guard.c)

The original RGB24 suite separately checks 123 direct cases, 4,096 sanitizer packets, two stock-encoded MOVs, the 50-frame generated FATE case and the 34-frame official 24-bit movie. The earlier RGB24 timing and optimization results retain their original source and compiler revisions. [RGB24 functional results](../results/qtrle/functional.json) · [RGB24 optimization results](../results/qtrle/README.md)

The patch includes LGPL-licensed FFmpeg context. The optional build selects FFmpeg’s version 3 license mode. [Upstream license texts](licenses)

The depth checker supplements the ordinary decoder comparison with additional pixel depths and external samples. Preserve its separate report rather than treating the ordinary comparison as coverage of every depth.
