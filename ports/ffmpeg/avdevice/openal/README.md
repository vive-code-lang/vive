# OpenAL capture

Surface selects the PCM representation, lists names, opens or closes the
endpoint, waits for samples and manages packet allocation. Its packet reader
rejects sample counts whose byte size exceeds FFmpeg's packet ABI.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for OpenAL input. The checked build uses `--enable-libvive-openal-capture`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/openal/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) uses virtual ALC entry points for
discovery and capture. It compares mono/stereo 8/16-bit PCM, empty blocking
and nonblocking queues, FFmpeg error codes, and packet disposal. The test
also checks a failed capture start and an invalid format.
