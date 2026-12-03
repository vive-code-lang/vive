# Command option context, help and capabilities

Six checked procedures replace eight FFmpeg 8.1.1 option callbacks and
lifecycle routines. Hardware initialization serves the normal callback and the
VAAPI and QSV aliases when those features are configured.

Surface releases per-stream specifiers, values, maps and attachments according
to their flags and types. It selects help sections and their option masks,
enumerates devices, selects a filter device and computes CPU soft and hard
limits. Field defaults, printing, device backends, allocation and the OS call
retain their native implementations.

The native check exercises four simulated platform configurations and compares tracked resource releases, help masks and devices.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/option_context"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_option_context
python3 ports/ffmpeg/fftools/option_context/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/option_context/check_native.py "$STOCK" "$CHECKED"
```
