# Video peak signal-to-noise ratio

FFmpeg's `psnr` compares each master frame with a time-matched reference, attaches the component and average errors to the master, and can write a per-frame statistics file. The native FFFrameSync API supplies the frame pair. The checked Surface workers select passthrough for a missing reference or a disabled filter.

- [pixels.vive](pixels.vive) computes squared differences using each plane's visible row width. The same workers back FFmpeg's `ff_psnr_init` DSP table. This covers other callers that use its row API.
- [measure.vive](measure.vive) derives each component's geometry, peak and sample-count weight from the pixel descriptor. It accumulates per-frame and lifetime errors. [report.vive](report.vive) produces named metadata, both statistics-file formats and the closing log.
- [frame.vive](frame.vive) handles setup, component slices, file ownership and frame delivery. The adapter borrows each plane using its signed stride and calls FFmpeg's allocation, logging and synchronization APIs.

From the repository root, build both binaries from the pinned FFmpeg archive and compare them.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.video_quality.psnr.build stock --out /tmp/video-psnr --archive ffmpeg.tar.gz
python3 -m avfilter.video_quality.psnr.build vive --out /tmp/video-psnr --archive ffmpeg.tar.gz
python3 -m avfilter.video_quality.psnr.check /tmp/video-psnr/stock/ffmpeg /tmp/video-psnr/vive/ffmpeg --native
make -C /tmp/video-psnr/vive fate-filter-refcmp-psnr-rgb fate-filter-refcmp-psnr-yuv
```

The native comparison exercises the row DSP directly, including a wide byte row whose 32-bit sum wraps. FFmpeg's x86 SSE2 implementation can also wrap its 32-bit partial sums in the 15-bit DSP used by XPSNR. The checked worker preserves this arithmetic when FFmpeg selects that implementation. Disabling CPU features selects the full 64-bit sum. Graph cases cover retained and reversed-stride planes, odd chroma dimensions, differing time bases, short references and caller-selected rounding.
