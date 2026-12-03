# AudioToolbox output

Surface opens the selected CoreAudio device, negotiates its PCM description
and schedules alternating AudioQueue buffers. A completion callback signals
the producer through a condition variable. Buffers can change size and a
queue or buffer that fails during setup is released. Apple HAL calls, storage
and synchronization use the platform adapter.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for AudioToolbox output on macOS. The checked build uses `--enable-libvive-at-queue`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/audiotoolbox/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) links the registered device to a
synthetic HAL and AudioQueue on macOS. The tests compare generated packet
bytes, stream format, UID selection and listing, then exercise a completion
thread, default device, signed 24-bit and unsigned big-endian audio, planar
double precision, queue setup failures and buffer reuse after enqueue failure.
