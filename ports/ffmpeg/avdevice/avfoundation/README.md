# AVFoundation packets

The reader selects the pending video or audio sample, converts its timestamp,
and owns the FFmpeg packet and sample reference through success or failure.
Planar audio interleaves by packed wire width, including three-byte PCM, and
scratch space grows when the device changes its callback block size. Video
packets expose exactly the visible image bytes.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for AVFoundation input on macOS. The checked build uses `--enable-libvive-avf-packet`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/avfoundation/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) sends memory-backed CMSampleBuffers
through the original Objective-C receivers into the registered read callback.
The fixture uses generated CoreMedia/CoreVideo buffers without opening a
capture device or display. It exercises both pending streams, timestamps,
packed and planar PCM, invalid sample geometry, a padded BGRA image and close
with an unread sample.
