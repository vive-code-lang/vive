# AVFoundation input selection

Surface parses video/audio URL components, applies explicit index overrides,
searches video, muxed, display and audio inputs, and opens and configures the
session. Apple supplies the discovery arrays, localized names, display IDs,
delivery objects and session operations. A rejected audio attachment ends
setup before the first-frame wait.

## Check the driver

Use [paired builds](../README.md#compare-device-behavior-without-hardware) configured for AVFoundation input on macOS. The checked build uses `--enable-libvive-avf-input`. From the Vive root, run

```sh
python3 ports/ffmpeg/avdevice/avfoundation_input/check.py --stock "$STOCK" --vive "$CHECKED"
```

The [fixture](check.py) runs the registered read_header in a
translation unit with generated device arrays, displays, input attachments
and capture sessions. It exercises names, defaults, numeric prefixes, muxed
precedence, display settings, index overrides and refusal paths. The test never
opens a system capture session.
