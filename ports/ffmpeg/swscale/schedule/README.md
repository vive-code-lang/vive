# Streaming row scheduling

The legacy scaler can receive source rows over several calls. Each destination
row has a luma filter and a chroma filter, which may read different source
intervals. `rows.vive` projects those intervals onto the input slices, reuses
buffered rows, and advances each horizontal stage only far enough to satisfy
the next vertical stage. When the current slice ends early, it records which
inputs are buffered and resumes at the same destination row.

The host adapter binds the row buffers and invokes FFmpeg's registered stage
function pointers. Surface selects the processing order, dither phases and
the output functions required for the final two rows.

Replay with `python3 ports/ffmpeg/swscale/schedule/check.py --stock STOCK
--vive VIVE --link LINK`. Tests include forward and bottom-first input,
requests for partial output, steep upscales and downscales, reused contexts,
and one- and three-thread delivery. Returned statuses and actual destination
bytes are compared in separate stock and Surface-linked processes.
