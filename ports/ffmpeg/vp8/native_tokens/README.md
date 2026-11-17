# Registered VP8 macroblock decoding

Apply [ffmpeg.patch](ffmpeg.patch) to FFmpeg 8.1.1 and configure with
`--enable-libvive-vp8-native-tokens`. The upstream package installs the
checked archive and adapter headers. FFmpeg's original VP8 decoder and lossy
WebP decoder then use three Surface entry points in `libavcodec/vp8.o`.

| Entry point | Work performed |
| --- | --- |
| `vp8_native_mb_header` | Segment and skip decisions, reference selection, luma and chroma modes, and 4×4 neighbor contexts |
| `vp8_native_inter_mvs` | Neighbor votes, reference sign bias, vector bounds, signed motion components, and split partition vectors |
| `vp8_native_mb_coefficients` | Y2, luma and chroma coefficient tokens, dequantization, scan order, nonzero caches, and the residual skip decision |

The reader uses the [shared VP8 cursor](../native_bits.vive) and
[VPx arithmetic decoder](../../vpx_range/range.vive). FFmpeg supplies padded
input, probability tables, native coefficient storage, the Walsh DSP callback
and the registered frame lifecycle. VP7 uses FFmpeg's original decoding path.

Run the differential check with the stock and enabled FFmpeg build directories.
Both builds need the VP8, VP7, WebP and rawvideo codecs, the IVF, AVI and image
demuxers, the rawvideo muxer, and file and pipe protocols.

```sh
python3 ports/ffmpeg/vp8/native_tokens/check.py \
  --stock "$STOCK" --checked "$CHECKED" --samples "$SAMPLES" --results "$REPORT"
```

The check reads IVF streams from `vp8-test-vectors-r1/`, verifies accompanying
published frame MD5s, and compares all output bytes at their native dimensions.
It also exercises the Sintel sign-bias stream, slice threading, the VP7 Potter
sample and lossy RGB and RGBA WebP images from the FFmpeg FATE collection.
