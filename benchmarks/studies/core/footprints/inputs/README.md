# FIFO input sources

`fifo.vive` is the complete checked FIFO source at `d969caada8c358588a2f3b7412242ab78180037a:ports/ffmpeg/avutil/fifo/fifo.vive`. Applying `fifo-alias-repair.patch` reconstructs the same path at `b2d49672e94e50b778f1a06b6311d41170b6e8c0`. The accompanying `byte_io.vive` and `ring_ranges.vive` imports come from `core/std` and are identical in both revisions. The original upstream FIFO implementation belongs to FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Upstream license](../../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)

The issuer patches reconstruct only the original NativeMain, Lean dependencies, runtime and package inputs used by this study. Their public base, Git revisions, exact file sets and changed-file counts are recorded together. [Issuer inventory](issuers.json)
