# H.264 pixel DSP

The H.264 decoder uses this table for two operations on its decoded planes. [edge.vive](edge.vive) applies normal and intra deblocking across four independently controlled segments. [weight.vive](weight.vive) weights one predictor in place or blends a second predictor into it at widths 2, 4, 8 and 16. Both support 8-, 9-, 10-, 12- and 14-bit samples and signed pitches. For overlapping predictor buffers the checked worker reads each shared byte from the destination, preserving the scalar FFmpeg scan order.

The combined FFmpeg build enables `--enable-libvive-avc-pixel-dsp`. One installer sets the deblock, weight and biweight callbacks after FFmpeg selects the remaining DSP functions for the host. The adapter describes the original storage, pixel depth and geometry. Surface owns boundary filtering, rounding, prediction and clipping. [Registered entry point](ffmpeg.patch)

Set `FFMPEG_ARCHIVE` to the pinned FFmpeg 8.1.1 archive. From the repository root run

```sh
D=/tmp/vive-avc-pixels
H="$PWD/ports/ffmpeg/h26x"
export PYTHONPATH=ports/ffmpeg
python3 -m h26x.avc_pixel_dsp.build stock --out "$D" --archive "$FFMPEG_ARCHIVE" --core "$PWD/core"
python3 -m h26x.avc_pixel_dsp.build vive --out "$D" --archive "$FFMPEG_ARCHIVE" --core "$PWD/core"
for test in check weight_check; do
  make -C "$D/stock" -f Makefile -f "$H/service_check.mk" \
    CHECK_SOURCE="$H/avc_pixel_dsp/$test.c" CHECK_LIB="$D/link/libvive_avc_pixel_dsp.a" \
    CHECK_OUT="$D/$test" "$D/$test"
  "$D/$test"
done
```

[edge_words.vive](edge_words.vive) preserves the native 10-bit deblocking writes when a damaged picture contains samples wider than its advertised depth. NEON filters chroma in groups of eight and clips the center samples in every stored lane. SSE2 and AVX also store clipped centers for inactive lanes in luma and chroma. The scalar implementation touches only samples that pass its tests. The FFmpeg callback acts deterministically on its actual storage. [Direct storage comparison](storage_check.c) · [Registration and damaged-frame results](storage-qualification.json)

The direct differentials compare complete planes with the original FFmpeg callbacks. They exercise strict deblocking thresholds, MBAFF, chroma geometry, signed weight and offset extremes, chroma and luma rounding, empty blocks, forward and backward predictor overlap, high-depth odd byte pitches and both byte orders.

The checked inverse transforms and pixel callbacks can initialize the whole H.264 DSP table together. With both features enabled, the decoder skips construction of the original pixel kernels. Partial configurations retain FFmpeg’s normal dispatch for the other callback family. The native start-code finder and the optional loop-filter strength callback remain independent. [Object and dispatch measurements](dispatch-qualification.json)
