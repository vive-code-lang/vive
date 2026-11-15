# Packed image resizing

`vive_sws_resize` resizes one image into a disjoint destination of the same
packed format. It accepts point, bilinear and the default bicubic filter
(B=0, C=0.6). The positive byte strides can include padding. On success,
`written` is one past the last active destination byte. A refused format,
geometry, buffer, alias or workspace allocation leaves the destination and
result untouched. [ABI](resize.h) · [Entry and point loop](resize.vive)

| Packed format | Point | Bilinear and default bicubic |
| --- | --- | --- |
| Gray, Gray16BE, RGB24, RGB48BE, RGBA, YA8, YA16BE | All destination widths | All destination widths in the direct-filter profile |
| Monow, Monob | All widths, including stock's spare bits | Destination widths divisible by eight, or unchanged dimensions |

Both axes accept 1–8,192 pixels and the stock scaler's representable 16.16
increment (at least 10). Filtered axes require their initial four-aligned
tap count to be below 256. This admits large downscales while excluding stock
multi-pass cascades. The interpolated monochrome boundary matters because the
pinned platform can place different bits beyond the logical end of a partial
destination byte depending on its SIMD filter path. Same-size calls copy the
whole active row, including that last byte. The profile uses default untagged
range, color and dither settings. It does not resize and convert between
different formats in one call.

The checked weight builder chooses the source position, trims insignificant
coefficients, folds samples at image borders and carries quantization error
between coefficients. Horizontal coefficients are normalized to 16,384 and
vertical coefficients to 4,096. The implementation generates them before
publishing output. Its grayscale paths retain the pinned output rounding for
one-tap, two-tap and general gray/alpha filters. RGB paths work in stock's
limited-range BT.601 intermediate, including paired horizontal chroma when an
even-width RGB source shrinks by at least twofold. [Weight construction](weights.vive) ·
[Gray and monochrome filters](gray_resize.vive) · [RGB filters](rgb_resize.vive)

No filter context persists between calls. The general RGB path explicitly
allocates its input working plane, an intermediate holding four samples per
horizontal output position and source row, and horizontal/vertical
coefficient tables. The grayscale path stores one intermediate word per
horizontal output position and source row, reusing it for alpha. Checked
owners release every allocation on normal and refused exits.

## Pixel and ownership checks

FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` supplied
1,183 rawvideo oracle frames across deterministic random geometries, high
contrast patterns, edge codes, up/downscaling, one-pixel axes and row
strides. The 2,366 checked calls matched all 4,488,178 active oracle bytes
while retaining padding. Every explicit bicubic output also matched an
FFmpeg command with the filter flag omitted. A separate 512-frame sequence
exercised every one of the 16,777,216 24-bit RGB triplets in **each** of RGB24
and RGBA, including all 256 alpha values, through a real 256×256→256×257
point resize. [Final results](geometry.json) · [Earlier point profile](geometry-point.json)

The independent C caller linked the pinned stock libswscale and reproduced
its CLI oracle using real aligned AVFrames in 81 cases. The checked source
and test caller ran with AddressSanitizer and UndefinedBehaviorSanitizer.
Refusing its allocations one by one exercised 236 cleanup paths; each
retained the destination, padding and result sentinel and released all live
allocations. The linked stock library used its normal build. [Native results](geometry-native.json)

```sh
python3 ports/ffmpeg/swscale/geometry_check.py --exhaustive-point --report geometry.json
python3 ports/ffmpeg/swscale/geometry_native.py --report geometry-native.json
```

These commands default to the compiler archive
`fc5d5d5307b5efda65744ae73528238c06740a34` and the repository's pinned
FFmpeg build. Supply `--native-c` and either `--stock` or
`--stock-build` to select the same tools at another location.

Use `--stock /path/to/ffmpeg` to override the geometry checker’s cached reference executable and `--native-c` to select the compiler. The exhaustive point option expands the comparison across the full 24-bit RGB space, so leave it off for ordinary geometry iteration.
