# PulseAudio packets

The input assembles libpulse fragments without splitting the next queued
fragment, skips holes, and accounts for signed capture latency. Playback
observes stream state while waiting for writable space and records timestamps
after successful submissions. The registered uncoded-frame and output-time
callbacks use the same stream.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for PulseAudio input and output with libpulse. The checked build uses `--enable-libvive-pulse-pcm`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/pulse/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) compiles the registered translation
units with injectable context storage and links an in-memory libpulse backend.
It checks waits, holes, fragmented packets, signed latency, failed drops,
failed timing operations, nonblocking playback, disconnected streams and
writable notifications. No audio server is contacted.
