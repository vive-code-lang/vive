# FFmpeg video data scope

The `video-datascope` provider installs the pixel reader and text renderer shared by
FFmpeg 8.1.1's `datascope`, `pixscope`, and `oscilloscope`. The `datascope`
renderer lays out axes, formats digits, samples frame planes, chooses cell colors,
and partitions columns between FFmpeg slice workers in checked Vive. FFmpeg
provides frame allocation, font data, glyph blending, rectangle fills and the
thread pool.

Run `python3 check.py STOCK_FFMPEG SELECTED_FFMPEG` for raw frame comparisons
through the public command. FFmpeg 8.1.1 has no dedicated FATE target for these
three filters. At this checkpoint the other two filters use the shared workers
while their own analysis and rendering loops still use the upstream implementation.
