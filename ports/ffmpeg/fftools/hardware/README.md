# FFmpeg command hardware devices

The registered command calls eight checked Surface procedures from
`fftools/ffmpeg_hw.o`. They parse the type, optional name, device and
options in `-init_hw_device`, resolve derived-device sources, allocate
unique automatic names, look up devices by name or unambiguous type, choose
the explicit or last registered filter device, and release the registry.

Libavutil supplies device type names, dictionary decoding, allocation, buffer
references, and the native driver constructors. The checked parser chooses
between direct and derived creation and owns the corresponding cleanup paths.

Set `stock` to a configured FFmpeg build and `out` to a scratch directory,
then run from the repository root.

```sh
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$stock" --out "$out" ffmpeg_hw
python3 ports/ffmpeg/fftools/hardware/check.py "$stock/ffmpeg" "$out/ffmpeg"
python3 ports/ffmpeg/fftools/hardware/check_native.py "$stock" "$out"
```

The first suite compares the actual hardware and device listings, invalid
requests, and a software frame sent through automatic acceleration selection.
The second replaces the two driver constructors with memory-backed devices
and uses FFmpeg's native option parsing, registry, reference management and
filter path. It checks direct and derived selection, a live derived reference
after registry teardown, and failure cleanup. See the [qualification
receipt](qualification.json).
