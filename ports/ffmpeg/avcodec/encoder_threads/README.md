# Frame encoder workers

`queue.vive` assigns input frames to workers and retires encoded packets in input order. Workers can finish out of order. Empty results and codec errors occupy their normal ring slots, so draining has the same observable order. `lifetime.vive` selects threading for each encoder, copies a context for each worker, and releases partly initialized workers after a failure. The adapter owns FFmpeg structures, frame and packet references, codec callbacks, and native synchronization primitives.

Each successful launch extends the pool’s pending prefix. Close stops the queue and joins that prefix in reverse order. A refused join leaves the remaining workers and every task allocation intact. A retry resumes with the same worker. FFmpeg’s void close API aborts on refusal because it cannot return ownership to its caller. The test injects a refusal after one successful join and retries through FFmpeg.

From `ports/ffmpeg`, build the pinned stock and checked tools, compare callback histories and codec options, then run the original encoder tests. `ARCHIVE` is the FFmpeg 8.1.1 tarball and `SAMPLES` is the FATE sample directory.

```sh
python3 -m avcodec.encoder_threads.build stock --out /tmp/ffmpeg-encoders --archive "$ARCHIVE"
python3 -m avcodec.encoder_threads.build vive --out /tmp/ffmpeg-encoders --archive "$ARCHIVE"
python3 -m avcodec.encoder_threads.check /tmp/ffmpeg-encoders/stock /tmp/ffmpeg-encoders/vive
make -C /tmp/ffmpeg-encoders/vive SAMPLES="$SAMPLES" fate-vcodec
```
