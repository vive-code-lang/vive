# Public format and calendar parsers

Build pinned FFmpeg 8.1.1 with `--enable-libvive-parseutils` to use Surface through the nine public functions in `libavutil/parseutils.h`.

[Video parsing](video.vive) handles numeric dimensions and separators, rational reduction, and the retry used for very small or large frame rates. It preserves partial writes when the first integer in a ratio is valid and the rest is refused. It delegates expression-valued ratios to FFmpeg's public expression API. The [abbreviation table](video_aliases.vive) defines the 55 size names and eight named rates.

[Color parsing](color.vive) handles the 140 [named colors](colors.vive), hexadecimal forms, random colors and alpha overrides. A public color name and its RGB triplet retain stable native addresses. A caller can supply a positive length for a color without a NUL terminator. Both parsing and error messages respect that span. The stock 8.1.1 implementation reads the next page for a six-byte hexadecimal color ending at a protected page. The public test exercises that boundary for success and refusal.

[Calendar parsing](calendar.vive) covers the supported strptime directives, UTC calendar arithmetic, signed durations and timezone offsets. System clock access and the platform's local timezone conversion are native boundaries. [Query parsing](tag.vive) operates on checked byte views. If the caller passes overlapping strings, the parser sees writes through the shared destination while scanning later keys.

Run `make fate-parseutils` in a configured FFmpeg build for the upstream reference. To compare public results, caller output fields, bounds and diagnostics across installed locales, run:

```sh
python3 ports/ffmpeg/avutil/parseutils/check.py --stock "$STOCK" --vive "$VIVE" --work /tmp/vive-parseutils
```
