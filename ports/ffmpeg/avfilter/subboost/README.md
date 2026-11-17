# Subwoofer boost

FFmpeg’s registered `asubboost` filter runs the low-pass biquad, delay feedback, envelope and wet/dry mix in [subwoofer.vive](subwoofer.vive). It keeps one delay ring and three history values per selected channel. Changing the delay takes effect on the next ring advance. Timeline bypass still updates history. Coefficients are normalized before their feedback signs are reversed so the caller's floating-point rounding mode is preserved.

[frame.vive](frame.vive) handles configuration, runtime option updates, slice ranges, channel selection and the choice to reuse or allocate a frame. The adapter borrows native planar doubles for each slice, calls FFmpeg's channel-layout and allocation APIs, and forwards the finished frame.

Run `python3 -m avfilter.subboost.check STOCK/ffmpeg VIVE/ffmpeg --api` with `ports/ffmpeg` on `PYTHONPATH`. The command compares PCM, frame checksums and timestamps across ring wraps, layout changes, disabled intervals and invalid options. The public C client holds an input frame so each rounding-mode comparison exercises a separate output buffer.
