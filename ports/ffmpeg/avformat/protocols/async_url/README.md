# Asynchronous URL prefetch

`async.vive` owns foreground reads, the read-back window, background seeks, cancellation and thread startup and shutdown. Reads return available data promptly. A short forward seek consumes buffered or newly arriving data. A larger seek is posted to the worker, which resets the FIFO after a successful child seek.

The host supplies pthread operations, AVFifo storage, the nested URL and the caller's interrupt callback. The worker obtains a contiguous FIFO write range under the mutex, releases the mutex during the blocking child read, and reacquires it before AVFifo publishes the write. The interrupt flag also supports calls from the nested transport while that mutex is released.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-async` in the candidate for [`libavformat/async.c`](ffmpeg.patch).

`python3 ports/ffmpeg/avformat/protocols/async_url/check.py "$OUT"` runs real threaded callbacks and a pipe-to-pipe `ffmpeg` stream. The histories cross the 4 MiB read-back window, force a seek beyond the 8 MiB FIFO, exercise a short forward seek to EOF on a pipe, and interrupt a worker reading from a local TCP peer that keeps its connection open.
