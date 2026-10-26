# QuickTime Animation encoding

The registered FFmpeg 8.1.1 QTRLE encoder accepts RGB24, big-endian RGB555, ARGB and GRAY8. The grayscale width must be divisible by four. QuickTime’s grayscale palette orders white first, so the encoder complements each gray byte before writing. FFmpeg’s MOV demuxer supplies the reversed 256-entry palette on read. Arbitrary PAL8 input is refused by both encoders. [Checked encoder](../qtrle_encode.vive) · [Pinned FFmpeg encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/qtrleenc.c)

Vive chooses the keyframe from the previous-frame presence, ordinal and GOP setting. It finds the first and last changed rows of a delta. For each selected row, it computes the suffix costs and wire commands from right to left, with the same skip/repeat/literal tie breaks as FFmpeg, then emits those commands from left to right. A GRAY8 unit contains four samples. The other three formats use one pixel per unit. An unchanged delta is seven bytes. FFmpeg still allocates packet and scratch storage, supplies bounded input planes, retains the last AVFrame and publishes the packet. The encoder-specific patch excludes native packet planning and writing from the enabled build. [FFmpeg adapter](qtrle_encode_adapter.h) · [Registration patch](qtrle_encode.patch)

## Qualification

Stock and checked FFmpeg encoded the same 20 profiles. The 200 packets matched byte for byte across 106,820 compressed bytes, including key flags, packet timestamps and durations. The corpus exercises whole-row keys, interior-row deltas, duplicates, GOPs 0, 5, 17, 3 and −3, and the 254-unit skip, 128-unit repeat and 127-unit literal limits. The stock and checked decoders each decoded both writers’ MOVs, reproducing all 2,187,560 bytes of authored native output across the four combinations. Gray output comparisons include both the indices and all 256 palette entries. ARGB comparisons include alpha. [Raw results](../results/qtrle/encode.json)

The public libavcodec client ran both encoders with positive and negative pitched frames, for 800 packets independently compared with stock. It sent the same AVFrame and backing a second time on the first duplicate. It then called `av_frame_make_writable` and overwrote the caller’s pixels after each send. Both encoders retained a second reference to the encoded input backing. Additional palette storage on GRAY8 input changed between frames and had no effect on the packets. Both encoders returned `EINVAL` for PAL8, RGBA and GRAY8 width 7. [Public AVCodec client](qtrle_encode_api.c)

Both builds passed the upstream generated `fate-vsynth1-qtrle` target. Substituting a refusing checked encoder stopped each of the four registered input formats before a packet was emitted. The standalone source also ran 280 direct cases and 200 exact-allocation ASan/UBSan calls involving undersized current, previous, scratch and destination spans. [Checker](../qtrle_encode_check.py) · [Sanitizer driver](qtrle_encode_guard.c)

The experiments used FFmpeg commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, Core compiler `fc5d5d5307b5efda65744ae73528238c06740a34`, Lean 4.19.0, Apple Clang 21.0.0 and arm64 macOS. The encoder build applies the decoder patch from `efe68163` and the additional encoder patch to separate stock and hybrid build directories. The paired encoders retain FFmpeg’s `av_frame_replace` behavior when taking the next reference. Native AVFrame allocation and reference failures remain in FFmpeg’s custody.

```sh
python3 ports/ffmpeg/upstream/qtrle_encode_build.py \
  --native-c /path/to/fc5d5d53/core/.lake/build/bin/nativeC
python3 ports/ffmpeg/qtrle_encode_check.py --sanitize --fate --report qtrle-encode.json
```

The patch includes LGPL-licensed FFmpeg context. The optional build uses FFmpeg’s version 3 license mode. [Upstream license texts](licenses)
