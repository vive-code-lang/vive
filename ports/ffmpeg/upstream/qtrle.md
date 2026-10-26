# RGB24 QuickTime Animation decoding

The optional FFmpeg 8.1.1 flag `--enable-libvive-qtrle` sends 24-bit QuickTime Animation packets to Vive. The encoder, MOV demuxer, timestamp handling and AVFrame allocation remain in FFmpeg. Disabling the option selects the upstream decoder. The other QTRLE color depths use FFmpeg’s existing implementation. [Checked decoder](../qtrle.vive) · [Pinned FFmpeg decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/qtrle.c)

## Packet and frame ownership

A packet selects all display rows or an explicit range. Its row programs skip existing pixels, copy literal RGB triples, repeat a color, or end a row. Vive checks the declared chunk length, both optional header fields, offsets, payload lengths and every run against the logical row width. The first pass counts written pixels and classifies the frame as unchanged, partial, or a complete replacement. A partial or duplicate packet requires a preceding image. The encoder’s seven-byte duplicate and complete all-skipped rows reuse the existing frame. [Pinned encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/qtrleenc.c)

The adapter validates each command it will execute before requesting a writable AVFrame. When all selected rows finish, unused bytes can remain inside the declared chunk. Padding can also follow the chunk. FFmpeg’s `ff_reget_buffer` reuses an unshared backing or copies it when another output holds a reference. Vive receives the visible extent, absolute stride and display orientation, and updates only the requested pixels. Inter-row padding, skipped pixels and prior outputs survive. A malformed command is rejected before frame mutation. A later FFmpeg allocation or frame-property failure can discard the decoder’s internal reference. [Host adapter](qtrle_adapter.h)

The single-call `vive_qtrle_rgb24` entry preflights its packet and destination before the first store. It returns 0 for unchanged, 1 for a delta, and 2 for a complete replacement. The FFmpeg adapter calls the lower-level `vive_qtrle_rgb24_pass` twice, first with a zero-length destination and then with the same immutable packet and dimensions. This lets it obtain writable storage only after admission. Packed RGB reads and writes use the ordinary checked three-byte layout; no codec-specific compiler operation is required.

The port deliberately rejects a truncated color, zero interior skip or row-crossing run instead of publishing a partial frame. In the recovery test, stock FFmpeg published a changed prefix from the damaged packet. Vive returned `AVERROR_INVALIDDATA`; the next duplicate shared the exact preceding backing, the following valid delta used its pixels, and a later key frame decoded correctly. This held for positive and negative strides. The test retained the original key and delta outputs throughout. [Stateful libavcodec test](qtrle_api.c) · [Functional results and FATE receipts](../results/qtrle/functional.json)

## Reproduce

From the Vive repository root, with the pinned FFmpeg archive in the local research cache:

```sh
python3 ports/ffmpeg/upstream/qtrle_build.py
python3 ports/ffmpeg/qtrle_check.py --sanitize --fate
python3 ports/ffmpeg/qtrle_check.py --sanitize --samples /path/to/fate-samples
```

The direct checks cover 123 pixel/canary cases, including padded bottom-up rows, maximal literal/repeat lengths, truncated packets and deterministic frame updates. A separate ASan/UBSan executable runs 4,096 packets with exactly sized source and destination allocations. Two stock-encoded MOVs contain 13 frames each, including three keys, seven deltas and three duplicates. Both decoders reproduced the original 190,242 RGB bytes. Relinking FFmpeg with a refusing planning function failed the registered decoder and produced no video. [Runner and fixture generation](../qtrle_check.py)

The generated public target `fate-vsynth1-qtrle` passed in both builds. Its MOV contains 50 RGB24 frames at 352×288. With the optional official sample directory, `fate-qtrle-24bit` also passed in both builds. Its 34 RGB24 frames at 160×120 matched byte for byte across all 1,958,400 decoded bytes. The external FATE movie is not part of this repository. [Upstream FATE target](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/qtrle.mak) · [Official sample](https://fate-suite.ffmpeg.org/qtrle/aletrek-rle.mov)

The patch includes LGPL-licensed FFmpeg context. The optional build selects FFmpeg’s version 3 license mode. [Upstream license texts](licenses)

