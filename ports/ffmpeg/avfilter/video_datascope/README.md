# FFmpeg data, pixel and oscilloscope filters

The `video-datascope` provider installs checked Surface workers behind the
registered FFmpeg 8.1.1 filters in `vf_datascope.c`.

- `datascope` partitions columns across threads, lays out axes, samples planar
  and packed pixels, and renders each component as a decimal or hexadecimal number.
- `pixscope` selects a window, enlarges the sampled pixels, and computes the
  minimum, maximum, mean, RMS and standard deviation for each channel.
- `oscilloscope` samples a clipped Bresenham line, draws its trace and grid,
  and computes the displayed channel statistics.

FFmpeg provides frame allocation and submission, option parsing, pixel-format
descriptors, color conversion, rectangle and glyph blending, and the thread pool.
The C adapters bind those APIs and frame storage to the checked workers.

Run `python3 check.py STOCK_FFMPEG SELECTED_FFMPEG --samples FATE_SAMPLES` to
compare decoded output bytes. The suite covers 8-, 10-, and 16-bit inputs, negative
line sizes, runtime commands, and decoded frames from `filter/cropdetect.mp4`.
FFmpeg 8.1.1 has no dedicated FATE target for these three filters.
