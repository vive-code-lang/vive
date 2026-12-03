# FFmpeg synchronization queue

The registered command uses checked Surface to synchronize limiting and
non-limiting streams. Packet and frame queues share the same timestamp policy.
A queue releases timestamped media up to the earliest limiting stream head.
When buffered media exceeds the selected duration, a heartbeat advances the
streams holding the oldest media back.

| Module | Behavior |
| --- | --- |
| `timeline.vive` | Select stream heads across different time bases, propagate limiting-stream completion, and advance lagging streams on overflow. |
| `send.vive` | Construct streams, rescale heads on a time-base change, calculate frame ends, count samples and frames, enforce the requested limits, and tear down queues. |
| `receive.vive` | Select the next available item, distinguish EOF from EAGAIN, split aligned audio by reference, copy misaligned and joined frames, and return remaining samples at EOF. |

FFmpeg supplies the native container FIFO, timestamp rescaling and comparison,
audio plane and channel-layout APIs, allocator, CPU alignment and media
reference operations. The scheduler and muxer continue to call the public
`sq_*` functions.

The audio jobs require PCM, AAC and asetnsamples.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/sync_queue"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_sync_queue
python3 ports/ffmpeg/fftools/sync_queue/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg" --audio
python3 ports/ffmpeg/fftools/sync_queue/check_native.py "$STOCK" "$CHECKED"
python3 ports/ffmpeg/fftools/sync_queue/check_trace.py "$STOCK" "$CHECKED"
```

The short-buffer CLI fixture uses one interleaved input to give both queues the
same arrival order. The native fixtures check timestamps, sample bytes and
buffer ownership. See the [qualification receipt](qualification.json).
