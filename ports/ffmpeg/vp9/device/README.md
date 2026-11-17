# VP9 device pictures

FFmpeg calls the checked picture builder from its registered NVDEC, VAAPI and VDPAU decoders. Surface translates frame headers and reference slots into driver fields, including signed deltas, segment parameters, tile sizes and surface IDs. The C adapters bind those values to each SDK's typed fields and call its FFmpeg submission interface. VDPAU receives a start-code prefix with each slice. VAAPI releases a rejected submission through FFmpeg's cancellation callback.

The [encoder sources](../encode_device/) implement the VAAPI and QSV rules. The VAAPI encoder assigns the eight reference slots across a GOP, computes quantizers for each picture type and chooses the number of tile columns from the source width.

To compare decoded frames on a device, build upstream and checked FFmpeg with the same SDK and enabled hwaccel. The probe requests the selected hardware format, downloads every frame in the driver's own format and compares the visible bytes and decoder status for every input.

```sh
python3 ports/ffmpeg/vp9/device/check.py --stock /tmp/stock --vive /tmp/checked --samples /tmp/fate-suite --device cuda --selector 0
```

On Linux, the submission checks call the registered entry points and intercept their driver calls. They compare complete SDK structures and return values, including failed submissions. The decode check needs paired builds with all three accelerators. The encoder check needs paired builds with the VAAPI VP9 encoder.

```sh
python3 ports/ffmpeg/vp9/device/check_submission.py --stock /tmp/stock --vive /tmp/checked
python3 ports/ffmpeg/vp9/device/check_submission.py --stock /tmp/stock --vive /tmp/checked --va-encoder
```
