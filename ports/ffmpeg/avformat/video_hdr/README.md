# Static HDR metadata in video containers

MOV stores mastering primaries, white point, luminance, light levels and
ambient viewing conditions in five atom types. The two mastering formats
order the color channels differently and use different units. The Surface
reader handles those differences, duplicate atoms and the stage at which
each atom allocates stream metadata. The writer emits `mdcv`, `clli` and
`amve` when their public stream side data is present.

The Matroska Colour element stores color-space and chroma-siting enums,
integer light levels and floating-point mastering data. Surface decides
which fields to publish and which elements to write. FFmpeg supplies AVIO,
the EBML writer, stream side-data ownership and rational approximation.

Enable `--enable-libvive-video-hdr` on pinned FFmpeg to run the comparison.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
python3 ports/ffmpeg/avformat/video_hdr/check.py "$STOCK" "$CHECKED" --samples "$SAMPLES"
```

The check compares direct callbacks, then remuxes HEVC and ProRes through
MOV or MP4 and Matroska in both directions. An H.264 ambient-viewing sample
exercises MOV and MP4. The check reads the public metadata and decodes the
video after each container change.
