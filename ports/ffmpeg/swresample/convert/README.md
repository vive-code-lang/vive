# Audio sample conversion

The registered FFmpeg converter accepts U8, S16, S32, S64, float, and double in packed or planar form. Surface selects the input channel and strides, reads its sample representation, scales or clips it, and writes the destination. A channel map can mute a channel or send it to a different output. Like formats preserve every bit, including NaN payloads. [Conversion](convert.vive) · [Frame traversal](frame.vive)

FFmpeg’s vector prefix and scalar tail can produce different PCM at ties, on overflow, or when input and output share storage. For example, its AArch64 same-layout float-to-S16 kernel rounds Q31 to Q15. Its planar-to-packed kernel takes the high half instead. The checked path honors the CPU features and alignment that select each rule. When stores can overwrite future input, Surface preserves the order in which the original vector loop reads and publishes each group.

The adapter supplies FFmpeg’s plane pointers, temporary register storage, and CPU flags. Surface uses the standard library’s ambient floating-point operations for casts, scaling, and rounding. The C boundary supplies the platform’s 32-bit-long rounding on ILP32 targets and raises the invalid-operation exception in portable vector fallbacks. [Adapter](swr_convert_vive.h) · [Machine conversions](../../../../core/std/native/float_to_int.vive) · [Host floating environment](ambient.c)

## Compare with FFmpeg 8.1.1

Give the differential runner a pristine upstream source tree and its configured stock build containing libavutil and libswresample. It compiles the registered candidate and checks public API and direct conversions against the stock implementation. It covers all format and layout pairs, vector prefixes and tails, four floating rounding modes, clipping, subnormals, infinities, NaNs, mapped and muted channels, and shared buffers. A separate check compares the little- and big-endian forms of each format pair.

```sh
python3 ports/ffmpeg/swresample/convert/check.py \
  --source /path/to/ffmpeg-8.1.1 --stock /path/to/configured-stock \
  --out /tmp/swr-convert-check
```

To qualify an existing FFbuild compilation, also pass `--candidate-object /path/to/libswresample/audioconvert.o` and `--provider-archive /path/to/libvive_swr.a`. The object and archive must come from the same source revision.
