# H.264 spatial intra prediction

The checked FFmpeg build installs the shared spatial prediction table directly. H.264 uses 52 luma, chroma and lossless callbacks at depths 8, 9, 10, 12 and 14. SVQ3, RealVideo and VP7/VP8 use the same table with their own plane interpolation, directional prediction and true-motion rules. Native sample, coefficient and block-offset byte order follows the target C compiler. [H.264 predictors](../h264_pred.vive) · [Other codec modes and registered checks](../h26x/prediction/) · [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264pred.c)

The same registered DSP table serves SVQ3, RV40, VP7 and VP8. FFmpeg selects each codec’s available modes during initialization. The codec-specific predictions use the same destination and stride ABI as H.264. [Codec-specific predictors](../h26x/prediction/codecs.vive)

On native M5 Max and Xeon, all 128 H.264 conformance inputs matched stock on frame checksums and exit status (13,808 frames and seven strict failures per host). On emulated big-endian PowerPC64, 37,440 direct predictor comparisons matched the pinned FFmpeg scalar table, including all five sample depths, both stride signs and separate or aliased top-right inputs. All 30 refused calls left the buffers and result unchanged. Stock and checked builds agreed on 19 inputs through both file and pipe (352 output frames, six matching strict failures). This set included 12- and 14-bit CAVLC, lossless 4:4:4 and field-coded 4:2:2.

## Compare the prediction callbacks

Complete the [shared source and compiler setup](README.md#prepare-the-source-and-compiler), then run the following from the Vive root. Build matched stock and prediction variants. The checker compares decoded frames and traces the actual callbacks. It saves the compared streams for a subsequent timing run.

```sh
OUT=.research-cache/ffmpeg/h264-pred-spatial
python3 ports/ffmpeg/upstream/h264_pred_build.py stock --out "$OUT"
python3 ports/ffmpeg/upstream/h264_pred_build.py vive --out "$OUT"
python3 ports/ffmpeg/h264_pred_check.py --stock "$OUT/stock" --vive "$OUT/vive" \
  --evidence "$OUT/evidence" --json "$OUT/check.json"
```

For additional chroma profiles, run the [reconstruction check](h264_idct.md#compare-the-reconstruction-callbacks) with a libx264 encoder. Pass the same `--encoder "$H264_ENCODER"` and `--extended .research-cache/ffmpeg/h264-idct-reconstruction/evidence` to the prediction checker. The [benchmark driver](../h264_pred_bench.py) uses streams from the extended comparison. The sections below give each measured callback set and its inputs. [Earlier benchmark instructions](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/upstream/h264_pred.md#whole-decoder-timing-with-nineteen-entries)

## Lossless prediction and residuals

The final ten callbacks implement directional lossless reconstruction at 4×4 and 8×8, filtered 8×8, and groups of 4×4 blocks for 16×16 luma or 8×8/8×16 chroma. They accumulate each coefficient into the prior sample along a row or column and clear the consumed coefficient block. Arithmetic wraps at the native pixel storage width. Grouped blocks validate the signed offset table, plane and all coefficient storage before writing, then follow FFmpeg's block order. The 8×16 chroma table skips four offsets between upper and lower halves. [Ordinary source](../h264_pred.vive)

On macOS arm64 and Linux x86-64, the unmodified stock, checked release and test-instrumented decoders matched on 20 streams, 384 frames and 24,456,192 decoded bytes. The two host reports agreed on all 126,047 checked predictor calls. All 65 supported size/mode combinations executed, including 8,631 lossless calls. Two independently regenerable eight-frame streams checked against original synthetic pixels exercise both the historical unfiltered 8×8 treatment (x264 core 142) and current filtered treatment (core 164), along with both chroma geometries. [Per-stream results](h264_pred_lossless_results.json) · [Fixtures and source provenance](../h264_pred_streams/README.md)

Core `9791ff06a823d48a2da45a1c500b3bc279f325f6` emitted the six C units used on both hosts. The Mac build used that compiler tree's `vive_core.h` (8,447 bytes) and `allocation.h` (442 bytes). The original Linux build used its separately staged copies of `vive_core.h` (8,117 bytes) and `allocation.h` (531 bytes), which match Git `bd01da5f38a3a80228766e9cd4baabfb79b5a61e` byte for byte. The Linux release and timed objects used Clang 18.1.3. The Linux guard and test-trace checked objects used GCC 13.3.

The direct guard completed 37,440 calls against FFmpeg's portable reference function pointers and 30 failure cases. It checked both the plane and the cleared coefficient arrays, unsigned sample-width wrapping, negative strides, all legal depths, and group failure on a final out-of-range offset with both buffers and the result untouched. The guard instrumented both the emitted C and FFmpeg's corresponding portable reference code with ASan/UBSan. High-depth trial coefficients stayed within the signed range of the reference addition while exercising both signs and pixel-width wrapping. Real decoder tests ran the ordinary optimized builds. Bounded plane construction, the C compiler and FFmpeg callback allocation guarantees remain trusted.

Using the same CPU and balanced three-arm method as the previous checkpoint, the lossless inputs took 1.019–1.064× stock decoder time. Adding the ten callbacks to the previous 42 took 1.024–1.047× as long on those inputs. The 12 rounds used the original pinned 8/10-bit reconstruction streams plus the new legacy/current lossless streams. Stock, previous 42 and new 52 were each timed in the same round. Of 252 intervals, 144 were shorter than 100 ms. The functional traces attribute all 8,631 lossless calls to those four lossless inputs. The three ordinary controls made no calls to the added predictors. The 8,631 new traced callbacks exercised 8- and 10-bit pictures. A group event counts one public group call, which can reconstruct several internal tiles. The traces come from separate functional runs. [Raw observations, interquartile ranges and per-arm throughput](h264_pred_lossless_f89.json)

| Stream | All 52 / stock | All 52 / previous 42 |
| --- | ---: | ---: |
| Baseline 8-bit | 1.102 | 0.988 |
| High 8-bit | 1.109 | 0.997 |
| High 10 | 1.047 | 0.998 |
| 4:2:0, 8-bit lossless | 1.034 | 1.045 |
| 4:4:4, 10-bit lossless | 1.019 | 1.024 |
| Legacy x264 142, 4:2:0 lossless | 1.064 | 1.047 |
| Current x264 164, 4:2:2 lossless | 1.043 | 1.037 |

## Earlier forty-two-entry filtered 8×8 luma registration

The twelve high-profile luma predictors use a filtered top/left boundary. The adapter supplies the native plane, the actual neighbor availability flags, and 50 bytes of disjoint stack workspace. Checked code captures the filtered neighboring samples before writing the destination and applies each directional interpolation. Top-right samples replicate the last top sample when unavailable. Bounds checks admit only the neighbors used by the selected mode, and return failure before storing into an inadmissible picture. [Checked predictor and interpolation](../h264_pred.vive)

The same eighteen FFmpeg streams decoded identically to stock on both macOS arm64 and Linux x86-64. The trace recorded 4,816 calls to the new filtered block, including every mode. Across all predictors there were 114,924 calls and 53 distinct shape/mode combinations. The sanitizer guard compared 33,120 direct calls across all five depths, both stride signs, tight rows, and all four combinations of the two availability flags. Seven additional refusals left the destination and supplied workspace unchanged, bringing the total to 22. [Counts by stream and mode](h264_pred_filtered_results.json)

On the seven original timing inputs, adding filtered luma to the thirty-entry build took 0.988–1.039× as long. The largest median difference was on High 8-bit. Registering all forty-two entries took 1.028–1.210× the stock decoder's time. Hardware, packet replay, and the 12-round balanced three-arm design match the chroma methodology below. The filtered campaign used fresh same-round measurements for all three binaries. The timer covers decoding preloaded packets and frames. Of 252 timed intervals, 144 were shorter than 100 ms. The functional traces for the timed inputs exercised eleven filtered modes, with no new calls on Baseline or the two generated intra16 streams. The rare MBAFF fixtures were functional checks outside the timing cohort. [Raw timing, interquartile ranges and throughput](h264_pred_filtered_f89.json)

| Stream | All forty-two / stock | All forty-two / previous thirty |
| --- | ---: | ---: |
| Baseline 8-bit | 1.112 | 0.994 |
| High 8-bit | 1.099 | 1.039 |
| High 10 | 1.065 | 1.015 |
| Intra 16×16, 8-bit | 1.210 | 0.995 |
| Intra 16×16, 10-bit | 1.202 | 0.988 |
| High 4:2:2, 8-bit | 1.028 | 0.999 |
| High 4:2:2, 10-bit field | 1.033 | 1.000 |

## Earlier thirty-entry chroma registration

The eleven chroma callback entries operate on either an 8×8 or an 8×16 block according to the chroma format. They implement horizontal, vertical, plane, combined and one-edge DC, midpoint, and the four partial-left DC cases for macroblock-adaptive frame/field decoding. The checked source admits only the available edges. With a tightly packed 8×16 destination, the first left sample in the lower half can alias the last destination in the upper half. The checked program computes and writes the two halves in FFmpeg's order in those cases. The host adapter supplies one plane and a signed stride.

On arm64 macOS and x86-64 Linux, stock FFmpeg, the checked release and instrumented checked release produced identical full output for all 368 frames and 24,241,152 native-plane bytes across 18 streams. The two hosts recorded the same 110,108 checked predictor calls, including 18,900 chroma calls. Every one of the 41 tested block shapes and modes ran in these decoders. Four independently decodable field-coded fixtures exercised all four partial-left modes at both chroma sizes. A sanitizer-instrumented guard compared 21,600 callback outputs to FFmpeg's selected portable functions across five depths and both stride signs. Its 15 refusals preserved the destination and scalar result. The full FFmpeg decoders used their ordinary configurations. [Per-stream counts](h264_pred_chroma_results.json) · [Fixture sources](../h264_pred_streams/README.md)

The original publisher used a clean Core compiler at `9791ff06a823d48a2da45a1c500b3bc279f325f6`. One three-arm run compared stock, the nineteen previously published luma entries at `a3450f28` and all thirty entries. All three builds used Clang 18.1.3, NASM and normal runtime CPU dispatch. Each of the seven inputs ran through 12 rounds with all six arm orders represented twice. Each observation timed 12 warmed, complete single-thread decodes on Xeon Platinum 8573C CPU 42 with sibling 43 idle. The decoder consumed preloaded packets, reconstructed and released every frame, and flushed before returning. Ratios are medians of same-round elapsed times. [Raw observations, IQRs and throughput](h264_pred_chroma_f89.json)

| Stream | All thirty / stock | All thirty / previous nineteen |
| --- | ---: | ---: |
| Baseline 8-bit | 1.108 | 1.027 |
| High 8-bit | 1.074 | 1.024 |
| High 10 | 1.047 | 1.016 |
| Intra 16×16, 8-bit | 1.216 | 1.055 |
| Intra 16×16, 10-bit | 1.232 | 1.057 |
| High 4:2:2, 8-bit | 1.038 | 1.018 |
| High 4:2:2, 10-bit field | 1.032 | 1.009 |

To reproduce the three-arm campaign, use `--previous <published-19-build>` as well as `--stock` and `--vive` in the benchmark command below, with `--cpu 42 --pairs 12 --repeats 12 --cases baseline high high10 intra16-8 intra16-10 yuv422p yuv422p10le-field`. The four partial-left clips run in the default correctness check and require no encoder. The 8/10-bit generated intra clips and reconstruction corpus provide the wider 18-stream replay.

## Earlier nineteen-entry registration

The opt-in `--enable-libvive-h264-pred` build installs all seven 16×16 and all twelve 4×4 luma prediction modes after FFmpeg selects its architecture-specific callbacks. It installs them only for H.264 on little-endian hosts, at native sample depths 8, 9, 10, 12 and 14. The C adapter describes one bounded plane containing the destination and only the neighbors required by the mode. For down-left and vertical-left 4×4 prediction, FFmpeg can provide four additional samples from the picture or a temporary fallback. The adapter copies that fixed native value before borrowing the plane. Checked Vive performs the direction, interpolation and writes. [Ordinary source](../h264_pred.vive) · [Pinned reference](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264pred_template.c)

On both macOS arm64 and Linux x86-64, the stock, release and test-only traced decoders matched across 356 frames and 23,565,312 raw bytes. Both hosts also produced identical per-stream counts for all 84,370 public predictor calls. The 82,002 4×4 calls include every directional and neighbor-specific DC mode. The independent guard compared 13,680 exact-extent registered calls against FFmpeg's CPU-forced stock implementation, including negative strides, separate and aliased top-right inputs, and every supported depth. Twelve missing-edge, short-plane and extreme-stride refusals preserved the buffers and scalar result. ASan/UBSan instrumented the checked C and guard; complete FFmpeg binaries used their ordinary configurations. [Nineteen-entry per-stream records](h264_pred_results.json)

## Whole-decoder timing with nineteen entries

On an Intel Xeon Platinum 8573C, the checked build's median time ranged from 1.051× to 1.094× stock on ordinary streams and from 1.183× to 1.184× on the generated intra streams. These are warmed whole-decoder results with the normal FFmpeg C and SIMD dispatch, including packet submission, frame reconstruction, delayed drain and frame release. Each case ran 12 balanced pairs, 12 decodes per observation, on logical CPU 42 with sibling 43 idle. Both builds used the same flags, Clang 18 and NASM. The intervals describe same-round paired ratios. [Nineteen-entry raw observations and per-arm throughput](h264_pred_f89.json)

| Stream | Checked/stock time | Paired IQR |
| --- | ---: | ---: |
| Baseline 8-bit | 1.094 | 0.997–1.189 |
| High 8-bit | 1.051 | 0.991–1.062 |
| High 10 | 1.058 | 1.037–1.094 |
| Intra 16×16, 8-bit | 1.183 | 1.142–1.201 |
| Intra 16×16, 10-bit | 1.184 | 1.135–1.201 |

The compressed stream is demuxed into retained packets before each timer starts. FFmpeg handles entropy, motion compensation and all other paths outside these nineteen H.264 callbacks. The 8×8 filtered-luma and chroma predictor tables are outside this checkpoint. FFmpeg's original allocation and neighboring-pixel guarantees, the native C translation and the C compiler remain trusted. This registration can coexist with the separate residual-DSP patch. The timing isolates prediction by using the opt-out residual decoder in both arms.

## Earlier seven-entry registration

The first opt-in slice installs all seven H.264 16×16 luma predictors after FFmpeg selects its architecture-specific functions. Its checked Core source supports vertical, horizontal, combined DC, plane, left-only DC, top-only DC and the bit-depth midpoint. It admits only the destination and the edges required by the selected mode. For example, ordinary DC can run without the top-left sample that plane prediction needs. FFmpeg supplies the native plane, signed stride and mode selection. [Pinned FFmpeg predictors](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264pred_template.c)

On a Mac, the stock, release and instrumented decoders matched on 356 frames and 23,565,312 raw bytes across fourteen streams. The trace recorded 1,035 vertical, 624 horizontal, 208 combined DC, 184 plane, 207 left DC, 55 top DC and 55 midpoint calls. The sanitized guard compared 5,040 exact-extent cases against FFmpeg's CPU-forced C predictor across 8-, 9-, 10-, 12- and 14-bit depths. Nine refused inputs preserved every byte and the scalar result. The same stock and release frame outputs matched in an independent Linux replay. [First-slice per-stream calls](h264_pred16_results.json)

### First-slice whole-decoder timing

On an Intel Xeon Platinum 8573C, the ordinary 16×16 source made little difference to the three retained 320×192 streams. The two all-intra streams, which exercise these predictors frequently, took 6.6% and 6.9% longer. The comparison changes only the H.264 predictor registration. It includes packet submission, frame reconstruction, flush and frame release on one pinned thread, using preloaded packets with the stock architecture dispatch enabled. Each case ran in 12 balanced pairs, with 12 full decodes per observation. The figures are paired checked/stock time ratios, with inclusive interquartile ranges. [Raw samples, time interval and per-arm throughput](h264_pred16_f89.json)

| Stream | Checked/stock time | IQR |
| --- | ---: | ---: |
| Baseline 8-bit | 1.001 | 0.995–1.020 |
| High 8-bit | 0.997 | 0.962–1.012 |
| High 10 | 1.002 | 1.001–1.020 |
| Intra 16×16, 8-bit | 1.066 | 1.051–1.073 |
| Intra 16×16, 10-bit | 1.069 | 1.060–1.079 |

The primary corpus comes from the checked residual-reconstruction fixture, including High 4:2:2, High 4:4:4 Predictive, lossless and three SPS depth probes with shared CAVLC slices. The predictor-specific fixtures add independent all-intra x264 streams with horizontal, vertical, uniform and sloped regions. Core commit `9791ff06a823d48a2da45a1c500b3bc279f325f6` exported the ordinary source as C. Both timed FFmpeg 8.1.1 binaries used Clang 18 and NASM on the same Linux CPU. The guard instruments the checked C and test code; complete decoder binaries run in the normal release configuration.

The prediction builder accepts `--out`, `--archive` and `--native-c`. Keep prediction measurements separate from the inverse-transform registration, even when both providers share an FFmpeg build.
