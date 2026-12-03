# ALSA driver negotiation

Surface owns the ordered ALSA hardware-parameter negotiation, period/buffer
sizing, channel permutation, xrun recovery, resource cleanup, and device-hint
selection. Layout-specific native callback types call one byte-oriented
permutation that also supports packed 24-bit and 64-bit data. Names and
descriptions returned by alsa-lib are released for accepted and rejected hints.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for ALSA input and output with alsa-lib. The checked build uses `--enable-libvive-alsa-driver`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/alsa_driver/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) opens alsa-lib's null PCM and provides
a synthetic hint list. It checks negotiation and refusal paths, control-clock
recovery, 5.0/5.1/7.1 permutations, byte precision and optional hint fields.
The [ALSA callback suite](../alsa/README.md) verifies the registered streams end to end.
