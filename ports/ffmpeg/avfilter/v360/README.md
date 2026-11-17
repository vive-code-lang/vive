# V360 video projections

The `--enable-libvive-v360` registration builds the eight interpolation windows
and signed fixed-point tap weights in Surface. Surface traverses each worker's
stereo views and planes, maps the pixels and clips 8- and 16-bit results. The
adapter binds FFmpeg's signed-stride source pointers, map tables and frames.

Surface computes rays and sample windows for all 25 output projections and
all 24 supported input projections. The cube layouts share face selection,
rotation, edge traversal and chroma-grid rounding. EAC preserves FFmpeg's
two-pixel padding. Dual fisheye, barrel, split barrel and truncated-square
pyramid use their respective atlas layouts.

Rotation, remap-table setup, configuration and frame lifecycle still use C.
The generic checked row is selected on all hosts in this provider.

Run `python3 -m avfilter.v360.build` with `PYTHONPATH=ports/ffmpeg` to build
stock and selected binaries. Pass them and a real video clip to `check.py`.
Its optional `--decode` accepts a full FFmpeg build when the focused binaries
only contain the rawvideo decoder. The comparisons use three decoded pictures,
all input/output projection choices and interpolation modes, negative stride,
stereo, alpha masks, runtime changes and invalid options.

The translated algorithms follow FFmpeg 8.1.1's LGPL-2.1-or-later license.
