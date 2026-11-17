# Pixel formats

Configure FFmpeg 8.1.1 with `--enable-libvive-pixdesc` to use the checked implementations of `libavutil/pixdesc.h`. The [catalog](descriptors.vive) defines the public names, aliases and component layouts for all 267 formats, including descriptors that describe hardware frames. The build lays out permanent native `AVPixFmtDescriptor` objects for C callers and a byte-addressable copy for the [lookup](lookup.vive) and [negotiation](negotiation.vive) procedures. Both layouts use the same checked data.

[Geometry](geometry.vive) calculates significant and padded pixel depth. A storage plane contributes its final component step, which matters for packed formats. Callers may supply their own descriptor. The image-line procedures read or update one component in caller-provided storage, including paletted and bit-packed formats. The [color labels](labels.vive) preserve the prefix lookup and enumeration order used by FFmpeg.

Run `make fate-pixfmt_best fate-imgutils` in a configured build. Compare the public format, loss and image-layout results against a stock build with:

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/pixdesc/check.c --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-pixdesc
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/imgutils/check.c --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-pixdesc-images
```
