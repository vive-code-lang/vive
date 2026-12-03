# Spherical projections in MOV and Matroska

`--enable-libvive-sphere-formats` connects the original MOV and Matroska
demuxers to Surface projection readers. MOV uses them for `sv3d`,
`vexu/proj/prji` and the older spherical-video UUID. Matroska uses them
for rectangular display matrices and equirectangular or cubemap track
projections. Both use the same checked crop calculation.

[mov.vive](mov.vive) reads through the existing AVIO cursor, so ignoring
an unknown atom leaves the cursor in the same position as FFmpeg.
[xml.vive](xml.vive) implements the UUID reader’s case-insensitive substring
rules, including its left-right stereo preference and handling of embedded
NULs. A replacement projection releases the mapping the MOV stream already
owns. [matroska.vive](matroska.vive) transfers a completed mapping to packet
side data and releases it on allocation failure. It uses the public display
matrix API for planar rotations. The native bridge retains the host C
conversion only for floating orientations outside the signed 16.16 range.

The direct client compares return codes, FFmpeg diagnostics, cursor and EOF
state, projection metadata and side-data payloads across truncated,
unsupported and valid inputs. With prepared stock and Surface FFmpeg trees,
run it from the repository root.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
python3 ports/ffmpeg/avformat/spherical/check.py "$STOCK" "$CHECKED" --samples "$SAMPLES"
make -C "$CHECKED" SAMPLES="$SAMPLES" fate-mov-spherical-mono \
  fate-matroska-spherical-mono fate-matroska-spherical-mono-remux
```
