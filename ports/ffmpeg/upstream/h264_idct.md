# H.264 inverse block reconstruction

The opt-in `--enable-libvive-h264-idct` build installs twelve reconstruction callbacks after FFmpeg selects its architecture-specific functions. Checked Vive computes 4×4 and 8×8 full and DC-only residual adds, selects skip/full/DC within the luma and chroma groups, transforms and dequantizes luma and chroma DC coefficients, and adds and clears 4×4 and 8×8 lossless residual blocks. FFmpeg supplies the plane and coefficient allocations, signed strides, block offsets and nonzero-count cache. The native library builder selects the target C compiler’s byte order. Both checked entry families use that order for 16- and 32-bit coefficients, high-depth samples and signed block offsets at depths 8, 9, 10, 12 and 14. [Checked source](../h264_idct_blocks.vive) · [Pinned FFmpeg inverse transforms](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264idct_template.c) · [Pinned bypass operations](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264addpx_template.c)

The group checks every candidate block offset before its first store. The full inverse transform narrows intermediate coefficients to the native 16- or 32-bit representation, then reconstructs and clips pixels. DC-only clears the leading coefficient. The installed x86 leaf clears two coefficients in the same 32-bit store as FFmpeg. Bypass adds the residual modulo the pixel's storage width and clears every coefficient. Dequantization writes only DC slots, leaving intervening AC coefficients intact. The standalone reconstruction build leaves entropy decoding, intra prediction, motion compensation, deblocking and frame management to FFmpeg. FFmpeg's pointer provenance, the C renderer and the C compiler remain trusted.

FFmpeg’s configured DSP table can select different intermediate precision for the same block shape. The checked 8-bit transform reproduces the installed table’s signed-word butterflies and rounding, including NEON’s final rounded shift and the bias used by x86 packed-word transforms. The x86 table also schedules adjacent 4×4 luma and 4:2:0 chroma blocks together when their shared nonzero count calls for reconstruction. At 10 bits, the x86 DC callback adds its rounded residual in a signed 16-bit lane before clipping the pixel. The portable path uses wide intermediates.

On M5 Max and Xeon, stock and checked decoders produced identical frame checksums and exit statuses for 128 H.264 conformance inputs on each machine (13,808 frames and seven strict decoding failures). Both native machines matched 4,608 additional whole-buffer comparisons at 8 bits. Xeon matched another 4,608 comparisons at 10 bits. These calls cover the installed callbacks with full-range coefficients and independent nonzero flags. An emulated big-endian PowerPC64 build matched 13,440 direct transform comparisons, preserved all 18 refused buffers, and matched stock on 13 streams delivered through files and pipes. Ten streams decoded successfully on each transport. Three 4:4:4 CABAC streams failed identically in that stock configuration. An independent I_PCM fixture produced the original 1,152 sample bytes. These runs measured functional behavior.

## Compare the reconstruction callbacks

Complete the [shared source and compiler setup](README.md#prepare-the-source-and-compiler), then run the following from the Vive root. Set `H264_ENCODER` to an FFmpeg executable with 8- and 10-bit libx264 support to generate additional stream profiles. Omit `--encoder` to use the bundled cases. The evidence directory contains encoded inputs, raw stock frames and five-byte callback records. The [prediction test](h264_pred.md#compare-the-prediction-callbacks) can reuse the extended stream set.

```sh
python3 ports/ffmpeg/upstream/h264_idct_build.py --mode both
python3 ports/ffmpeg/h264_idct_blocks_check.py --encoder "$H264_ENCODER" --sanitize \
  --json .research-cache/ffmpeg/h264-idct-reconstruction/checked.json \
  --evidence .research-cache/ffmpeg/h264-idct-reconstruction/evidence
```

## Retained reconstruction measurements

The stock, release and instrumented decoders produced identical output for 324 frames and 22,533,120 raw bytes across 12 streams. On the retained 48-frame High stream, FFmpeg called the direct full 8×8 function 1,222 times, the DC-only function 1,037 times and the grouped 8×8 function 1,394 times. The group inputs selected 2,458 full and 1,425 DC blocks. High 10 made 2,068 direct full calls, 68 direct DC calls and 2,251 group calls selecting 5,520 full and 2,072 DC blocks. The trace counts successful public calls. It classifies the incoming grouped blocks and checks the number of reconstructed samples returned by Vive. Each luma group counts once. The chroma boundary supplies two planes, so its rows count two public calls per grouped DSP invocation. Nested leaves do not add another callback record. [Per-stream callbacks, profiles and output sizes](h264_idct_blocks_results.json)

The independent x264 streams cover Baseline, High, High 10, High 4:2:2 at 8 and 10 bits including field coding, and High 4:4:4 Predictive at 8 and 10 bits. Two explicit QP-zero streams also matched the original uncompressed input. The 8-bit lossless stream executed 9,107 checked 4×4 bypass calls and 1,340 checked 8×8 calls. At 10 bits the counts were 14,505 and 4,896. Three additional High 4:4:4 Predictive SPS probes declare 9-, 12- and 14-bit depth while retaining the same CAVLC slices. Each exercised both full and DC-only grouped 8×8 blocks at the declared depth. These three streams share one residual sequence.

The sanitized guard matched 5,760 leaf calls, 4,800 grouped calls and 2,880 DC dequantizations against FFmpeg's C implementations. Eighteen short-view, alias, extreme-stride and invalid-offset refusals preserved both input buffers and the scalar result. ASan and UBSan instrumented the checked units, guard and directly instantiated upstream bypass helpers. The prebuilt stock IDCT object and complete decoder binaries ran in their ordinary configuration. No throughput measurement has been made for this twelve-slot build.

For that run, the six generated C translation units matched a fresh export from Core commit `9791ff06a823d48a2da45a1c500b3bc279f325f6`, built with pinned Lean 4.19.0. The retained macOS run used Apple Clang 21.0.0 and FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.

## Earlier 8-bit 4×4 substitution

The earlier opt-in `--enable-libvive-h264-idct` build installed checked Vive implementations of `H264DSPContext.idct_add` and `idct_dc_add` after FFmpeg selects its architecture-specific functions. It installed them for 8-bit little-endian decoding. All other slots retained FFmpeg's normal selection, including the grouped macroblock transforms, 8×8 transforms, bypass paths and higher bit depths.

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

In the earlier two-slot build, the 12-frame Baseline, High and High 10 streams each decoded byte-for-byte like stock. A private relink recorded both sides of each checked call during real decoding and replayed the predicted pixels and coefficients against the stock C function. Baseline made 728 full calls and 10 DC-only calls. High made 400 full calls and 17 DC-only calls. High 10 made zero checked calls. Both 8-bit streams included positive and negative coefficients. Their observed decoder stride was +64 bytes; negative strides were tested directly. This run records correctness, with no speed or whole-decoder replacement claim.

## Original M5 Max timing at `fba61b1`

On the retained 320×192 inputs, checked Vive took 5.24× the registered FFmpeg NEON time for the full transform and 3.58× for DC. The same complete Baseline and High decoders took 6.1% and 3.2% longer with the checked callbacks. Full decoder throughput includes the grouped and other DSP paths that the historical 4×4 registrations left upstream.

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

Use `h264_idct_build.py --mode both` for a matched stock/checked pair. The block checker compares reconstruction callbacks, while whole-decoder checks cover their integration into decoded pictures.
