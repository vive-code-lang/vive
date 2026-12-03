# QuickTime Animation encoding

The registered FFmpeg 8.1.1 QTRLE encoder accepts RGB24, big-endian RGB555, ARGB and GRAY8. The grayscale width must be divisible by four. QuickTime’s grayscale palette orders white first, so the encoder complements each gray byte before writing. FFmpeg’s MOV demuxer supplies the reversed 256-entry palette on read. Arbitrary PAL8 input is refused by both encoders. [Checked encoder](../qtrle_encode.vive) · [Pinned FFmpeg encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/qtrleenc.c)

Vive chooses the keyframe from the previous-frame presence, ordinal and GOP setting. It finds the first and last changed rows of a delta. For each selected row, it computes the suffix costs and wire commands from right to left, with the same skip/repeat/literal tie breaks as FFmpeg, then emits those commands from left to right. A GRAY8 unit contains four samples. The other three formats use one pixel per unit. An unchanged delta is seven bytes. FFmpeg allocates packet and scratch storage, supplies bounded input planes and publishes the packet. The enabled build excludes its original packet planner and writer. [FFmpeg adapter](qtrle_encode_adapter.h) · [Registration patch](qtrle_encode.patch)

## Retaining the previous frame

The original checked encoder at `e96e56d4d533fa1358e98219e130b341321a490c` used FFmpeg’s `av_frame_replace` after the packet succeeded. The selected encoder keeps two AVFrame descriptors. Vive takes the previous descriptor, an empty spare and the right to refill the temporarily empty context slot. It asks FFmpeg to reference the current picture into the spare. Success releases the old reference, swaps the descriptors and restores the slot. On failure, Vive restores the same previous descriptor and empty spare. Close consumes both descriptors. The trusted C operations allocate and free AVFrames, acquire and release AVBufferRefs, and transfer the physical pointers to and from the context slot. With refcounted input the codec retains the original pixel backing. [Checked history transitions](../qtrle_encode_history.vive) · [Native operations](qtrle_encode_history_host.h)

A public libavcodec client queued a different second image while the first output was pending. After receiving the first packet, it temporarily set FFmpeg’s real allocation cap to one byte and requested the queued output. All three encoders returned `ENOMEM` and released no packet. The caller then removed the cap and resent the first image. The checked exchange requires one more AVFrame descriptor per encoder instance. [Registered failure fixture](qtrle_encode_history_api.c) · [Separate stock, initial and selected results](../results/qtrle/encode-history.json)

| Registered encoder | References to the first backing, before → after refusal | Retry |
| --- | --- | --- |
| Stock FFmpeg 8.1.1 | 2 → 1 | 37-byte key |
| Initial checked encoder, FFmpeg-owned history | 2 → 1 | 37-byte key |
| Checked encoder and checked history | 2 → 2 | 7-byte duplicate |

The direct AVFrame test also checked failed initialization, repeated initialization, descriptor identity after a refused update, a successful retry, final buffer counts and refusal after close. Core rejected attempts to swap the previous/spare types, publish into the same vacancy twice or use the new previous owner on a failed acquisition. The ASan/UBSan client recompiles the checked history exports with instrumentation and links the ordinary pinned FFmpeg libraries. [Direct fixture](qtrle_encode_history_guard.c) · [Ownership checker](qtrle_encode_history_check.py)

## Qualification

Stock and checked FFmpeg encoded the same 20 profiles. The 200 packets matched byte for byte across 106,820 compressed bytes, including key flags, packet timestamps and durations. The corpus exercises whole-row keys, interior-row deltas, duplicates, GOPs 0, 5, 17, 3 and −3, and the 254-unit skip, 128-unit repeat and 127-unit literal limits. The stock and checked decoders each decoded both writers’ MOVs, reproducing all 2,187,560 bytes of authored native output across the four combinations. Gray comparisons include the indices and all 256 palette entries. ARGB comparisons include alpha. Every ordinary report field agreed between the two checked versions apart from the three additional history imports. [Initial raw results](../results/qtrle/encode.json) · [Checked-history raw results](../results/qtrle/encode-history-media.json)

The public libavcodec client ran both encoders with positive and negative pitched frames, for 800 packets independently compared with stock. It sent the same AVFrame and backing a second time on the first duplicate. It then called `av_frame_make_writable` and overwrote the caller’s pixels after each send. Both encoders retained a second reference to the encoded input backing. Additional palette storage on GRAY8 input changed between frames and had no effect on the packets. Both encoders returned `EINVAL` for PAL8, RGBA and GRAY8 width 7. [Public AVCodec client](qtrle_encode_api.c)

Both builds passed the upstream generated `fate-vsynth1-qtrle` target. Substituting a refusing checked encoder stopped each of the four registered input formats before a packet was emitted. The standalone source also ran 280 direct cases and 200 exact-allocation ASan/UBSan calls involving undersized current, previous, scratch and destination spans. [Checker](../qtrle_encode_check.py) · [Sanitizer driver](qtrle_encode_guard.c)

The experiments used FFmpeg commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, Core compiler `fc5d5d5307b5efda65744ae73528238c06740a34`, Lean 4.19.0, Apple Clang 21.0.0 and arm64 macOS. The build applies the decoder and encoder patches from this tree. The optional `--initial` argument to the ownership checker takes a checked encoder build from `e96e56d4` to reproduce the middle row of the failure table. To select the compiler from that run, use `--native-c` on the builder and `--vive-check` on the history checker.

## Check the current encoder

Complete the [shared source and compiler setup](README.md#prepare-the-source-and-compiler), then run the following from the Vive root. The history checker also uses Core's `vive` executable and reads the packet checker's report.

```sh
(cd core && lake build vive)
OUT=.research-cache/ffmpeg/qtrle-encode-managed
python3 ports/ffmpeg/upstream/qtrle_encode_build.py --out "$OUT"
python3 ports/ffmpeg/qtrle_encode_check.py --stock "$OUT/stock" --vive "$OUT/vive" \
  --sanitize --fate --report "$OUT/encode.json"
python3 ports/ffmpeg/upstream/qtrle_encode_history_check.py --stock "$OUT/stock" --checked "$OUT/vive" \
  --media-report "$OUT/encode.json" --report "$OUT/history.json"
```

The patch includes LGPL-licensed FFmpeg context. The optional build uses FFmpeg’s version 3 license mode. [Upstream license texts](licenses)

The history checker exercises frame-to-frame encoder state. Run it against the matched stock and Vive builds in addition to the ordinary packet comparison when changing previous-frame ownership.
