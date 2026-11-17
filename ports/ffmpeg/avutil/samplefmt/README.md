# Audio sample formats and buffers

All fourteen public functions from FFmpeg 8.1.1 `libavutil/samplefmt.c` run through this provider when `--enable-libvive-samplefmt` is selected. Surface maps formats to widths and names, lays out packed or planar storage, orders allocation and cleanup, and copies or silences sample ranges. Allocation initializes the live samples in each plane. Its alignment padding retains the allocator's bytes.

The adapter returns stable C strings and projects native pointer arrays into checked views. Disjoint source and destination ranges enter as separate loans. Overlapping ranges enter as one writable view for an overlap-safe move. FFmpeg supplies `av_malloc`, `av_calloc` and `av_free`. A negative size passed to `av_get_sample_fmt_string` uses the host libc's oversized `snprintf` behavior with the text produced by Surface.

Compare the public API through the combined stock and checked builds with the following command.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/samplefmt/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$TMPDIR/samplefmt"
```

The client compares the full returned values and bytes, including pointer offsets, truncated format strings, interleaved and planar copies, silence, and failures of either allocation.
