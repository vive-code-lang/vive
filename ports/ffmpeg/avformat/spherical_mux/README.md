# Spherical video in MOV and Matroska output

The MOV muxer writes Google's spherical video header, orientation and projection
boxes, and Apple's projection inside `vexu`. The Matroska muxer writes the
Projection element, its binary payload and its nonzero pose angles. A display
matrix supplies yaw and roll when the spherical side data is missing or
unsupported. The Surface procedures make those format decisions. FFmpeg still
owns the buffered AVIO and EBML writers, side-data storage, logging and libm.

Build pinned FFmpeg with the `sphere-mux` package. Enable `sphere-formats` and
`spherical` in the same build to use the Surface readers and public mapping
helpers. This command compares the candidate with a stock build.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
python3 ports/ffmpeg/avformat/spherical_mux/check.py "$STOCK" "$CHECKED" --samples "$SAMPLES"
```

The callback probe checks byte order, logging, AVIO errors and seek position,
EBML elements and references to the caller's projection buffer. The public
round-trips compare whole MOV, MP4 and Matroska files, ffprobe side data and
decoded frame checksums. The five-packet display matrix clip follows upstream
FATE's treatment of its truncated source file.
