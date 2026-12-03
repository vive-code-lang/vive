# sndio capture and playback

Surface negotiates the PCM layout, tracks hardware position from sndio's
move callback, timestamps each input block, and fills or flushes playback
buffers. It advances successful partial writes and flushes the final partial
block before closing the endpoint.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for sndio input and output. The checked build uses `--enable-libvive-sndio-device`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/sndio/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) runs both registered devices with
the sndio API serviced entirely from memory. It checks both wire byte orders,
positive and negative hardware delay, setup refusal, EOF, cross-packet
buffering, short writes and trailer I/O failure.
