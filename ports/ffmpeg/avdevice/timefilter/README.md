# Device clock tracking

ALSA, JACK, PulseAudio and Video4Linux capture use this delay-locked loop to
relate device ticks to wall time. The opaque state holds the latest cycle,
estimated tick length, two feedback gains and observation count. Surface owns
the state and update equations. The native adapter allocates the state and
preserves the binary64 ABI.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for a device that uses the time filter. The checked build uses `--enable-libvive-device-timefilter`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/timefilter/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) compares clock updates and predictions
bit for bit, including jitter and resets. When a platform does not configure a
consumer, `--archive LIBVIVE_TIMEFILTER_A` builds the patched timefilter.c
adapter directly against the pinned stock build.
