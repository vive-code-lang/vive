# HEVC format negotiation

`--enable-libvive-hevc-formats` moves the registered HEVC decoder’s pixel-format offers, multiview selection, alpha detection and stream metadata into Surface. For each software input format the port builds FFmpeg’s ordered list of enabled hardware formats, then offers the corresponding alpha format when available and the original software format. FFmpeg retains its public `get_format` callback. The caller can inspect the available views before it makes its selection. [Format and view policy](formats.vive) · [FFmpeg format bindings](hevc_formats_adapter.h)

Surface publishes cropped and coded dimensions, timing, color properties, chroma location and applicable SEI stream properties. The native bindings supply FFmpeg structures, rational reduction, pixel-format descriptors and side-data storage. [Metadata policy](metadata.vive) · [Pinned implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/hevcdec.c)

```sh
port=ports/ffmpeg/h26x/hevc_formats
build=/tmp/vive-hevc-formats
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/link/libvive_hevc_formats.a"
make -C "$build/vive" SAMPLES="$samples" fate-hevc
```

The direct control compares all 256 hardware capability masks, eleven input formats and alpha on/off with the pinned format lists. It also captures callback choices, stream fields, requested-view errors and partially allocated output lists. These checks exercise format negotiation. The registered FATE run decodes through the host’s enabled software configuration.
