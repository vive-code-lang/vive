# ALSA PCM I/O

The registered input and output use Surface to negotiate the stream,
accumulate capture periods, recover from xruns, submit output packets and
uncoded frames, and report playback timestamps. Capture retains a partial
period through EAGAIN and timestamps the first frame of the completed period.
Playback advances over positive short writes.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for ALSA input and output with alsa-lib. The checked build uses `--enable-libvive-alsa-pcm`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/alsa/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) opens only alsa-lib's null PCM and
supplies generated reads and counted writes. It exercises 2-, 6- and 8-channel
streams, channel order, uncoded-frame negotiation, timestamps, partial reads,
EOF-like zero progress, xruns and short writes.
