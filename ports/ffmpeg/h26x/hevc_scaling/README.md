# HEVC quantization matrices

FFmpeg 8.1.1 uses the same scaling-list parser for its sequence and picture
parameter sets. With `--enable-libvive-hevc-scaling`, Surface initializes
the default matrices, reads differential and predicted matrices in diagonal
scan order, and derives the missing 4:4:4 chroma matrices. It also selects
the SPS pixel format for 8-, 9-, 10- and 12-bit samples. Surface reads
the padded bitstream and returns the cursor on success and refusal.
The C adapter binds FFmpeg's diagnostic and pixel-format interfaces.
[Implementation](scaling.vive) · [Upstream ps.c](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/ps.c)

Run `python3 ports/ffmpeg/h26x/hevc_scaling/check.py --stock BUILD --out OUT
--fate-samples SAMPLES` with a stock FFmpeg build supporting HEVC, rawvideo
and framecrc. The check relinks the decoder with the changed parameter-set
object and runs the upstream SLIST A–D and QMATRIX 4:4:4 references on both
executables. The private differential compares every matrix byte, untouched
padding, partial writes, bit position, return value and diagnostics. Extra
elementary streams on the command line compare decoded frame checksums.
