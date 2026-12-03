# Matroska stereo modes

One Surface table maps Matroska StereoMode values to a public stereo layout,
eye order, and display-size divisors. The muxer uses it in reverse when a stream
carries stereo side data. Stream metadata takes precedence over file metadata,
then side data. A recognized metadata name wins over the numeric interpretation.
FFmpeg supplies dictionaries, C string and integer conversion functions, the
EBML writer and the public side-data allocator.

Configure the pinned build with `--enable-libvive-mkv-stereo`. This command
compares original callbacks, held-out Matroska and WebM files, and decoded video.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
python3 ports/ffmpeg/avformat/matroska_stereo/check.py "$STOCK" "$CHECKED" --samples "$SAMPLES"
```
