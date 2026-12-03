# Linux framebuffer

Surface selects the pixel format, owns the mapping lifetime, schedules capture,
enumerates devices, and copies visible rectangles between packets and the mapped
framebuffer. Capture and output use the same row geometry. A pan or packet that
does not fit is refused before the first write. Output clips translated images
to the screen on all four edges.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for framebuffer input and output on Linux. The checked build uses `--enable-libvive-fbdev-device`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/fbdev/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) links both builds to a generated array
in place of the Linux framebuffer. It checks paced and nonblocking capture,
six stock pixel layouts, panning, clipped output, row padding and device-list
ownership. The checked-only cases exercise conventional ABGR channel offsets,
zero coded-depth metadata, an oversized clipped frame, a short packet, and a
failed ioctl between successful device discoveries.
