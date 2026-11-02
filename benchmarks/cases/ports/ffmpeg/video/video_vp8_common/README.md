# VP8 decoder replays

The archived Linux decoder studies timed FFmpeg’s registered single-thread AVCodec on preloaded packets. Two of their inputs were WebM’s `vp80-00-comprehensive-002.ivf` (49 packets, 176×144) and `vp80-03-segmentation-1408.ivf` (20 packets, 352×288). The native cases time one public checked operation on resident inputs. FFmpeg setup, packet I/O, pixel checksums and fixture generation happen outside the timer. The full registered measurements and their source revisions are indexed in the video ledger. [Video ledger](../../../../../coverage/video.json) · [Pinned WebM vectors](https://chromium.googlesource.com/webm/vp8-test-vectors/+/8afcf0579a9d5221ff892dd197af21ac3d56962d/) · [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

| Corpus | What stock FFmpeg supplied |
| --- | --- |
| `packets.tsv` | Every uncompressed header and token partition size from the two clips. Unused payload is omitted. The 176×144 stream has one token partition per packet and the 352×288 stream has two. |
| `models.bin` | Compressed-header range cursors, compressed bytes consumed, 1,056 incoming and outgoing token probabilities and the skip model. All three key packets and ten inter packets per clip are retained. Key calls begin with a poisoned model to check initialization. |
| `edges.bin` | Callback arguments and pixels immediately before and after an inner luma, outer luma or chroma edge. Each case retains 24 observations from 25,242, 23,010 and 31,424 calls respectively. Both directions and both original clips occur. Neither stream called the simple filter. |
| `tiles.bin` | The stock edge-emulation callback’s actual source pixels and output tile at picture boundaries. Each case retains 16 observations from 64, 273 and 584 calls at extents 9×9, 13×13 and 21×21. Crops retain the signed origin. The checked source uses the original 21-byte scratch stride. |
| `motion.bin`, `transforms.bin` | Stock DSP output from 48 generated motion windows and 64 DCT/Walsh inputs. Inputs cover 4-, 8- and 16-pixel blocks, four/six-tap and bilinear phases, signed strides, zero/DC/AC residuals and the two DC-only callbacks. Intermediate pixels and coefficient consumption are checked. |
| `entropy.bin`, `tables.bin` | Stock FFmpeg’s arithmetic-decoder state and outputs for 48 coefficient blocks, 32 intra-mode blocks and 48 signed motion components. A seeded generator varies native cursors and contexts, then groups observations by decoded value. These cases use stock default model tables. The packet-model cases separately use the probabilities learned on the original clips. |
| Range sequences | The shipping reader and both archived candidates decode 32 consecutive symbols from the original zero, 0xff, alternating and pseudorandom families. Validation compares every bit, the canonical final cursor and the prefix written on exhaustion. |

The motion pass comes from `64e5a9889:ports/ffmpeg/vp8/motion.vive`. The clipped tile copies the corresponding loop in `inter_raster.vive` at that revision. The key/inter packet model runs `vp8_token_header` from `8b6aabd96:ports/ffmpeg/vp8/control.vive`. The packed native arithmetic and mode/coefficient callbacks come from `64e5a9889:ports/ffmpeg/vp8/{native_range,registered_coeffs,registered_modes}.vive`. The span and cache readers apply that revision’s retained experiment patches to `8b6aabd96:ports/ffmpeg/vp8/range.vive`. Import paths and private helper names are adjusted for the benchmark module layout. The archived coefficient rescans, AC-mask propagation and picture-level clearing are measured in their original whole-decoder receipts. The native transform cases expose each affected block class.

To regenerate the observations, use FFmpeg n8.1.1, a configured stock static build with its VP8 decoder enabled, and the two pinned IVF files in `$VECTORS`. The source-derived probability tables retain FFmpeg’s LGPL-2.1-or-later terms. On Linux, use `-Wl,--gc-sections` for the section linker option.

```sh
C=benchmarks/cases/ports/ffmpeg/video/video_vp8_common
cc -O2 -DHAVE_AV_CONFIG_H -ffunction-sections -fdata-sections -Wl,-dead_strip \
  -I "$STOCK" -I "$FFMPEG_SOURCE" "$C/dsp_capture.c" "$FFMPEG_SOURCE/libavcodec/mathtables.c" -o "$OUT/dsp"
"$OUT/dsp" "$OUT/motion.bin" "$OUT/transforms.bin"
cc -O2 -DHAVE_AV_CONFIG_H -ffunction-sections -fdata-sections -Wl,-dead_strip \
  -I "$STOCK" -I "$FFMPEG_SOURCE" "$C/entropy_capture.c" "$FFMPEG_SOURCE/libavcodec/vpx_rac.c" \
  "$FFMPEG_SOURCE/libavcodec/mathtables.c" "$FFMPEG_SOURCE/libavcodec/vp8data.c" -o "$OUT/entropy"
"$OUT/entropy" "$OUT/entropy.bin" "$OUT/tables.bin"
cc -O2 -I "$STOCK" -I "$FFMPEG_SOURCE" "$C/callback_capture.c" "$STOCK/libavcodec/libavcodec.a" "$STOCK/libavutil/libavutil.a" -lm -lz -pthread -o "$OUT/callbacks"
"$OUT/callbacks" "$VECTORS/vp80-00-comprehensive-002.ivf" "$VECTORS/vp80-03-segmentation-1408.ivf" \
  "$OUT/packets.tsv" "$OUT/edges.bin"
cc -O2 -I "$STOCK" -I "$FFMPEG_SOURCE" "$C/edge_capture.c" "$STOCK/libavcodec/libavcodec.a" "$STOCK/libavutil/libavutil.a" -lm -lz -pthread -o "$OUT/edge"
"$OUT/edge" "$VECTORS/vp80-00-comprehensive-002.ivf" "$VECTORS/vp80-03-segmentation-1408.ivf" "$OUT/tiles.bin"
python3 "$C/model_capture.py" "$FFMPEG_SOURCE" "$STOCK" "$VECTORS" "$OUT/model-work" "$OUT"
```

`mode-table.inc` renders the 927 bytes following the four 528-byte coefficient tables and the 38 motion probabilities in `tables.bin` for the C++ intra-mode control. The corresponding Rust control embeds the same binary table.
