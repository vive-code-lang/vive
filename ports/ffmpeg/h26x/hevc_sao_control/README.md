# HEVC sample adaptive offset

The HEVC decoder applies sample adaptive offset (SAO) one coding tree block at a time. Its neighbours may already have been filtered. The [controller](ctb.vive) chooses between the decoded frame and saved edge pixels for each halo segment, respects slice and tile boundaries, and restores PCM and transquant-bypass samples. The [pixel transfers](pixels.vive) preserve FFmpeg’s edge-cache layout and aligned copy widths. FFmpeg supplies its parameter sets, frame storage, scratch buffer and DSP table through the [adapter](ctb_adapter.h).

The `hevc-sao-control` feature installs this controller in `libavcodec/hevc/filter.c`. The `hevc-dsp` feature supplies the [per-pixel filters](../hevc_filter/sao.vive) called through its DSP table. The [deblocking controller](../hevc_deblock_control/) and [filter scheduler](../hevc_filter_schedule/) install the other filter decisions in that translation unit.

From the repository root, pass the pinned FFmpeg 8.1.1 source archive to the build and the upstream samples directory to FATE.

```sh
python3 ports/ffmpeg/h26x/hevc_sao_control/build.py vive --out /tmp/hevc-sao --archive "$FFMPEG_ARCHIVE"
make -C /tmp/hevc-sao/vive SAMPLES="$FATE_SAMPLES" fate-hevc
```

The [CTB oracle](check_pixels.c) compares whole planes, saved edges and filter state with FFmpeg after each CTB. It varies traversal order, slice/tile maps, bit depth, subsampling, pitch and protected regions. Use a configured stock HEVC build and the generated Surface archive to run it.

```sh
make -C "$STOCK" -f Makefile -f "$PWD/ports/ffmpeg/h26x/hevc_sao_control/client.mk" \
  VIVE_SAO_LIBRARY=/tmp/hevc-sao/link/libvive_hevc_sao_control.a hevc-sao-ctb-check
"$STOCK/hevc-sao-ctb-check"
```
