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

The registered map worker also computes the Euler rotation quaternion,
normalizes each ray, rotates and mirrors it, flips input coordinates, fills
the interpolation table and emits its alpha mask. The generic checked row
is selected on all hosts in this provider.

The live C boundary still negotiates pixel formats, configures projection
options and field of view, selects callbacks, allocates and frees tables,
partitions the geometry planes and exchanges AVFrames with the filter graph.
It handles initialization, runtime commands and resource errors.

The partial `config.vive`, `fov.vive` and `layout.vive` implement configuration
decisions, lens calculations, resolution changes, cube options and rotation
order. Their roots passed native source export. The registered build still
uses the original configuration code. To continue, bind the `ff_v360_*`
operations declared in `config.vive` to the existing context and FFmpeg
allocator, register its root in `build.py`, replace `config_output` in the
overlay and rerun the public comparison on both hosts. Frame delivery,
command handling and teardown remain subsequent work.

Run `python3 -m avfilter.v360.build` with `PYTHONPATH=ports/ffmpeg` to build
stock and selected binaries. Pass them and a real video clip to `check.py`.
Its optional `--decode` accepts a full FFmpeg build when the focused binaries
only contain the rawvideo decoder. The comparisons use three decoded pictures,
all input/output projection choices and interpolation modes, negative stride,
stereo, alpha masks, runtime changes and invalid options. On an Apple M5 Max
and an Intel Xeon Platinum 8573C, each run matched stock on 141 raw or
framecrc outputs from the FATE H.264 `crew_cif.nal` clip. Nine invalid
configurations matched the stock exit status and empty stdout on each host.

The translated algorithms follow FFmpeg 8.1.1's LGPL-2.1-or-later license.
