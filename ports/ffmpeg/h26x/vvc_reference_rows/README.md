# VVC reference progress

A frame worker waits for the reference rows its prediction blocks will read.
[collect.vive](collect.vive) visits the coding units in a CTU, including both
geometric partitions and each motion subblock, and reduces the highest required
row per reference. [listeners.vive](listeners.vive) registers one wait for each
reference used by the CTU. Intra slices require no pixel listeners.

For reference-picture resampling, [projection.vive](projection.vive) maps a motion
vector onto the reference using the same phase and step as the pixel interpolator.
It accounts for the filter taps and the span the edge copier reads, clips to the
reference subpicture, and converts each component back to luma row numbers.
Unscaled prediction retains FFmpeg's existing motion and refinement margins.

FFmpeg 8.1.1 computed the wait from the current coding unit's bottom row and a
scale factor. In the direct example, its edge copier reads reference row 131
while the worker asks for progress at row 68. With the corrected native control
and Surface the wait and read both reach 131. The probe labels source pixels by
row and reads the actual edge buffer. It then reports completed CTU rows through
the reference frame’s real progress callbacks. Pinned FFmpeg wakes after 128 rows
and copies an unfinished pixel. Both fixes wake after 192 and read the completed
row.

Build a pinned upstream decoder, corrected native decoder and registered decoder
with the usual VVC FATE dependencies. Pass their directories and the FATE samples
directory to `python3 ports/ffmpeg/h26x/vvc_reference_rows/check.py` in that
order. The checker drives the native CTU collector and scheduler through
geometric, affine, bidirectional, intra and missing-reference cases, and runs
all maintained VVC FATE references on four workers. Pass `--planes STREAM YUV`
for each independent pixel control to test one and four workers.
The [resampling tests](../vvc_resampling/check.py) generate streams and compare
VTM and scalar VVdeC.
