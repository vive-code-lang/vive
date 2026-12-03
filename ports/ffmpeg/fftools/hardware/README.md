# FFmpeg command hardware devices

The registered command calls eight checked Surface procedures from
`fftools/ffmpeg_hw.o`. They parse the type, optional name, device and
options in `-init_hw_device`, resolve derived-device sources, allocate
unique automatic names, look up devices by name or unambiguous type, choose
the explicit or last registered filter device, and release the registry.

Libavutil supplies device type names, dictionary decoding, allocation, buffer
references, and the native driver constructors. The checked parser chooses
between direct and derived creation and owns the corresponding cleanup paths.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/hardware"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_hw
python3 ports/ffmpeg/fftools/hardware/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/hardware/check_native.py "$STOCK" "$CHECKED"
```

The first suite compares the actual hardware and device listings, invalid
requests, and a software frame sent through automatic acceleration selection.
The second replaces the two driver constructors with memory-backed devices
and uses FFmpeg's native option parsing, registry, reference management and
filter path. It checks direct and derived selection, a live derived reference
after registry teardown, and failure cleanup. See the [qualification
receipt](qualification.json).
