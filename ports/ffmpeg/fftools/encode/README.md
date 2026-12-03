# FFmpeg command encoder

The registered FFmpeg command calls checked Surface for encoder startup,
per-frame and per-packet decisions, stream statistics, drain, and release.

| Module | Behavior |
| --- | --- |
| `open.vive` | Allocate and open the codec on its first frame, select raw depth and field order, negotiate frame and device contexts, initialize the output stream and return the required audio frame size. |
| `worker.vive` | Receive frames from the scheduler, enforce recording duration, choose forced keyframes by timestamps, expression, source flags or scene metadata, and drain or exit on codec and scheduler errors. |
| `packets.vive` | Submit input, drain available packets, publish encoding timestamps and counters, attach codec parameters to the first packet for loopback, and transfer packets to downstream consumers. |
| `subtitle.vive` | Preserve subtitle timestamps, packetize individual ASS rectangles, emit DVB draw and clear packets, and honor stream start and recording limits. |
| `stats.vive` | Format the configured pre/post statistics, choose quality and PSNR fields, and write versioned vstats output. |

FFmpeg supplies codec implementations, native frames, packets, side data and
buffer references, the hardware registry, the scheduler, AVExpr, libraries for
I/O and floating-point functions, and diagnostics. The loopback registration
setter and thread-name formatting remain at the C ABI.

The audio, subtitle and
native fixtures require a configuration with PCM, AAC, ASS, DVB subtitle and
video encoding.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/encode"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_encode
python3 ports/ffmpeg/fftools/encode/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/encode/check_media.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/encode/check_native.py "$STOCK" "$CHECKED"
```

The native fixture sends encoded subtitle packets through a real scheduler and
observes encoder timestamps on output packets at the muxer. It checks hardware
context selection with a controlled device registry and real reference-counted
buffers. The [qualification
receipt](qualification.json) records the stock comparisons and mutation controls.
