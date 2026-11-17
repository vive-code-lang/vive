# Audio amplitude filters

The registered FFmpeg 8.1.1 filters use these Surface routines when FFmpeg is configured with `--enable-libvive-amplitude`.

| Filter | Negotiated sample formats | Work in Surface |
| --- | --- | --- |
| `deesser` | Planar double | Update two alternating IIR histories per channel and select the input, filtered output or removed signal. [De-essing](../deesser/README.md) |
| `acontrast` | Packed and planar float or double | Normalize the binary32 option, shape each sample with two sines at its native precision, and write the result. |
| `dcshift` | Planar signed 32-bit | Calculate the limiter threshold, shift and limit each channel, truncate, and saturate to signed PCM. |
| `acrusher` | Packed double | Derive coefficients from AVOptions, hold samples per channel, quantize on a linear or logarithmic scale, mix, and advance the oscillator. |

All three share the checked [frame procedure](frame.vive). It writes directly into writable input. For shared input it allocates a destination, processes each plane, releases the original and forwards the replacement. FFmpeg provides the AVFrame storage, option parsing, generic timeline handling and libm calls. ACrusher's internal timeline leaves each disabled sample unchanged while its history and oscillator continue to advance.

FFmpeg compiles the generated Surface workers into `libavfilter` with its own target and floating-point contraction options. This matters when multiplying a sample by an option and adding another sample can round once or twice. ACrusher uses the native scalar calling convention for two expressions so a new sample and a held sample carrying different NaNs produce the same output payload as FFmpeg. Each filter uses FFmpeg’s original options and format negotiation.

## Compare the registered filters

Run from the repository root with the pinned FFmpeg source archive and a built `core/.lake/build/bin/nativeC`. The output directory holds the unpacked source, archives and executables.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.amplitude.build stock --out "$OUT" --archive "$FFMPEG_ARCHIVE"
python3 -m avfilter.amplitude.build vive --out "$OUT" --archive "$FFMPEG_ARCHIVE"
python3 -m avfilter.amplitude.check "$OUT/stock/ffmpeg" "$OUT/vive/ffmpeg"
cc -std=c11 -I"$OUT/link" ports/ffmpeg/avfilter/amplitude/check_frame.c "$OUT/link/libvive_amplitude.a" -o "$OUT/check-frame"
"$OUT/check-frame"
```

The differential checks compare PCM bytes and frame timestamps, durations and checksums. They also exercise a live option change, shared dry and processed branches, incompatible formats, and rejected options. The frame harness separately observes in-place forwarding, allocation failure, release after a refused plane, and the downstream return status.

FFmpeg 8.1.1 produced 59 identical outputs and 578 matching frame records in each of four comparisons on Apple M5 Max. Native ARM64 ran with contraction enabled and disabled. Translated x86-64 ran with FMA enabled and disabled. All four configurations matched on three rejected options and three incompatible formats. A shared `libavfilter` configured with only `dcshift` from this group also matched all 15 outputs.

One valid DC shift setting reaches undefined behavior in the upstream C conversion. With `shift=-0.25:limitergain=0.25`, the limiter maps `INT32_MIN` to negative infinity before passing it to a signed integer parameter. Surface saturates that sample to `INT32_MIN`, the result observed in the stock M5 builds.
