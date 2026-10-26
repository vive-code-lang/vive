# H.264 8-bit 4×4 inverse transform

The opt-in `--enable-libvive-h264-idct` build installs checked Vive implementations of `H264DSPContext.idct_add` and `idct_dc_add` after FFmpeg selects its architecture-specific functions. It installs them for 8-bit little-endian decoding. All other slots retain FFmpeg's normal selection, including the grouped macroblock transforms, 8×8 transforms, bypass paths and higher bit depths.

FFmpeg supplies the predicted pixels, a signed byte stride and a separate live block of 16 native `int16_t` coefficients. The C adapter derives the lowest-address row and the span containing all four rows. Vive checks the two byte-view lengths and the exported wrapper checks their separation. Vive handles sign extension, both inverse-transform passes, first-pass 16-bit narrowing, rounding, pixel saturation and coefficient clearing. The full transform clears all 16 coefficients. The DC-only transform clears just the first coefficient, as upstream does. FFmpeg still owns allocation, valid pointer origins, the DSP table and transform selection. The generated C compiler and host ABI remain trusted.

The checked source adapts FFmpeg's LGPL-2.1-or-later reference implementation. The upstream pin is `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Core provides packed reads from `32b6a25`, signed operations from `43dbca2` and whole-element checked writes from `d1d2fe3`. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264idct_template.c)

Run from the repository root with the pinned FFmpeg archive available in the shared port cache. Set `H264_ENCODER` to an FFmpeg executable with 8- and 10-bit libx264 encoding support.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/upstream/h264_idct_build.py
python3 ports/ffmpeg/h264_idct_check.py --sanitize --encoder "$H264_ENCODER" \
  --json .research-cache/ffmpeg/h264-idct/result.json
```

The native checker compared 4,708 synthetic cases against the unmodified FFmpeg C object, including full-range coefficients, both stride signs, overlapping rows, odd byte alignment and padded rows. All 12 short-view, extreme-stride and alias refusals preserved the supplied buffers and scalar output. ASan and UBSan passed 134 exact-allocation cases in the generated checked C.

The 12-frame Baseline, High and High 10 streams each decoded byte-for-byte like stock. A private relink recorded both sides of each checked call during real decoding and replayed the predicted pixels and coefficients against the stock C function. Baseline made 728 full calls and 10 DC-only calls. High made 400 full calls and 17 DC-only calls. High 10 made zero checked calls. Both 8-bit streams included positive and negative coefficients. Their observed decoder stride was +64 bytes; negative strides were tested directly. This run records correctness, with no speed or whole-decoder replacement claim.

## Original M5 Max timing at `fba61b1`

On the retained 320×192 inputs, checked Vive took 5.24× the registered FFmpeg NEON time for the full transform and 3.58× for DC. The same complete Baseline and High decoders took 6.1% and 3.2% longer with the checked callbacks. Full decoder throughput includes the grouped and other native DSP paths that neither registration changes.

| 8-bit callback | Stock NEON, ns/block | Stock C, ns/block | Vive, ns/block | Paired Vive/NEON, median [IQR] | Paired Vive/C, median [IQR] |
|---|---:|---:|---:|---:|---:|
| Full | 2.54 | 7.44 | 13.44 | 5.239 [5.196, 5.334] | 1.805 [1.778, 1.822] |
| DC only | 2.14 | 2.67 | 7.64 | 3.579 [3.464, 3.638] | 2.849 [2.790, 2.893] |

| Complete decoder | Stock, frames/s | Vive, frames/s | Paired Vive/stock time, median [IQR] |
|---|---:|---:|---:|
| Baseline 8-bit | 9,910 | 9,337 | 1.061 [1.044, 1.070] |
| High 8-bit | 8,386 | 8,150 | 1.032 [1.019, 1.038] |
| High 10 | 3,842 | 3,830 | 1.006 [0.992, 1.021] |

The experiment retained 34,901 full and 990 DC calls from real Baseline and High decoding. Every arm reproduced their output pixels and coefficient clearing. The stock table selected `ff_h264_idct_add_neon` and `ff_h264_idct_dc_add_neon`. Both High 10 clients selected the same C functions for those slots, made zero checked calls, and had an interquartile range spanning 1.0.

Twelve matched rounds ran on an Apple M5 Max from 09:47:40 to 09:47:58 UTC on October 26, 2026. Each callback observation timed 2,097,152 calls with input restoration outside the timer. Each decoder observation timed 1,152 frames through a warmed, single-thread decoder with preloaded packets. The ratios above are medians of same-round ratios. The intervals describe variation between rounds. [Raw observations](../results/h264-idct/m5max.json) · [Retained inputs and timer boundaries](../results/h264-idct/README.md)

## Selected packed full transform

The full transform now masks first-pass values to 16 bits, writes each coefficient as a checked `u16le` and clears the 32-byte block with four checked `u64le` stores. Its ARM64 code matched the full arm of a three-way experiment, where median time was 0.889× the original full callback (IQR 0.881–0.962) and 4.710× stock NEON (4.630–5.590). An experimental four-pixel DC kernel added source complexity for a 1.3% median callback reduction. The selected source retains the original DC routine.

In a fresh whole-decoder comparison against `fba61b1`, selected/original median times were 0.995× for Baseline, 0.998× for High and 0.996× for High 10. Each paired IQR included parity. Against FFmpeg stock, the final selector took 1.047× Baseline and 1.028× High time, with the unchanged High 10 control at 0.997×. The selected decoder produced 9,668, 8,122 and 3,852 frames/s respectively on the 320×192 corpus. [Selected timings and reproducibility](../results/h264-idct/README.md#selected-decoder) · [Compiled-code comparisons and correctness](../results/h264-idct/packed-selection-check.json)
