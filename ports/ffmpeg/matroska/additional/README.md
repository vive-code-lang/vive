# Matroska block additions

[additions.vive](additions.vive) resolves a track's BlockAddID mappings,
enforces the track maximum at FFmpeg's strict compliance level, and publishes
the corresponding packet side data. It keeps unknown block types with the
mapped 64-bit identifier. Registered Samsung HDR10+ data goes through FFmpeg's
HDR parser. Registered UK V-Nova data has the four-byte T.35 prefix
`b4 00 50 00`. The demuxer publishes the remaining LCEVC access unit as
`AV_PKT_DATA_LCEVC` so a video decoder or filter can apply the enhancement.
The [native correction](native-lcevc.patch) supports the same mapping in an
otherwise upstream build.

In FFmpeg 8.1.1, the AV1 sample below yields a 428×240 base image because
the enhancement bytes are only available as opaque Matroska side data. Its
30 typed packets supply the enhancement for all 30 images. With a CPU libaom
decoder and LCEVC SDK, the corrected path returns 854×480 display images.

Use `STOCK` and `CHECKED` from the [build guide](../../libraries.md#choose-the-build)
and `SAMPLES` from the [FATE setup](../../upstream/fate/README.md#add-the-official-samples).

```sh
python3 ports/ffmpeg/matroska/additional/check.py "$STOCK" "$CHECKED" "$SAMPLES/lcevc/L_AV1_854x480p_8bit8bit_2D_dd.mkv" --hdr-sample "$SAMPLES/mkv/hdr10_plus_vp9_sample.webm"
```

Use a Matroska demuxer in both builds and enable `--enable-libvive-mkv-additional`
in the Surface build. The packet checks run without an enhancement SDK. With
`--sdk`, enable `libaom-av1`, `--enable-liblcevc-dec`, and framecrc and rawvideo outputs.
The checker compares against pinned and independently corrected native objects,
including unknown registrations, malformed HDR, allocation failures, and
preservation of every enhancement byte. It also compares enhanced plane bytes and
the base output when exporting enhancement side data.
