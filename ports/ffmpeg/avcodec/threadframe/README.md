# Decoder frame workers

`--enable-libvive-threadframe` runs FFmpeg's frame reference transfer, buffer acquisition, field progress and setup completion through [threadframe.vive](threadframe.vive). Decoders call the usual `ff_thread_*` functions. A frame records its two field owners independently. The checked transfer preserves that ownership even when acquiring the underlying AVFrame fails.

Each field's owner advances a signed progress counter using the same [wait and publication algorithm](../progressframe/signal.vive) as pooled decoder pictures. A reader first issues an acquire load. If the producer has not reached the requested value, it waits on the owning worker's condition and rechecks after every wakeup. The producer publishes with a release store. Surface also decides when buffers may be requested and when hardware state must be serialized or passed to the following worker. The [worker loop and packet scheduler](workers.vive) queue all frames produced by a packet before returning its terminal error. Workers hand off codec and hardware state through [context.vive](context.vive). [lifetime.vive](lifetime.vive) owns startup and teardown. It records the point at which each partly constructed worker can be destroyed, calls the matching codec close callback, and joins running threads. FFmpeg supplies the codec callbacks, frame and RefStruct operations, allocation, atomics, mutexes and condition variables. In builds without threads, frame ownership and buffer requests still use Surface.

To compare the registered programs with stock FFmpeg, set `FFMPEG_ARCHIVE` to the pinned 8.1.1 codeload archive and `FATE_SAMPLES` to the upstream samples.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-threadframe
for mode in stock vive; do
  python3 -m avcodec.threadframe.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-h264 fate-hevc fate-vvc fate-vp8 fate-vp9
done
python3 -m avcodec.threadframe.check "$w/stock" "$w/vive"
```

The direct comparison records AVFrame and progress custody, buffer refusals, setup state, and hardware ownership. Three pthreads wait on separate field thresholds. The test wakes them before either field advances, then verifies that each exits at its own threshold. A small decoder returns several frames and an error from one packet. It exercises packet ordering, drain, flush, shared references, partial initialization, native allocation failures and codec close ordering. The frame driver also compares buffer and reference behavior in builds configured with all thread backends disabled.
