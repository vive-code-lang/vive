# H.264 inverse-transform benchmark data

The three elementary streams contain 48 frames each at 320×192. The deterministic source mixes directional ramps and XOR textures. The generator and encoder settings are in `../../h264_idct_bench.py`. Baseline and High exercise checked 8-bit transforms. High 10 is a decoder control whose registered coefficients and pixels stay on the stock path. Retaining the exact encoded bytes allows replay without an external encoder.

`residuals.bin.gz` contains the ordered capture from the Baseline run followed by the High run. Each 101-byte record has a one-byte callback kind (0 for full, 1 for DC), a four-byte little-endian signed stride, 16 predicted pixels in logical row order, 32 coefficient bytes, 16 result pixels and 32 resulting coefficient bytes. All observed strides are +320 bytes. Capture counts describe decoder calls during stream acquisition and decoding. They are not unique blocks per output frame.

`m5max.json` records the host, C compiler, fixture generation, FFmpeg pin, selected function names, observation window, raw per-arm times and derived summaries. Each `pairs` row is one case in one round. `ns` is the total timed nanoseconds for that arm's block or frame count. The per-arm summaries use the sample median. The paired summaries divide Vive time per item by the same round's control time per item, then compute the median and inclusive quartiles over rounds.

To reproduce the original baseline, use the source and harness at `c1f9a4d`, which contains the `fba61b1` transform. From the repository root, build the stock and opt-in profile, qualify the retained streams, then measure on a quiet Apple Silicon machine. The script verifies that the stock clients selected FFmpeg's NEON full and DC functions before admitting these controls.

```sh
python3 ports/ffmpeg/upstream/h264_idct_build.py
python3 ports/ffmpeg/h264_idct_bench.py qualify
python3 ports/ffmpeg/h264_idct_bench.py measure --json .research-cache/ffmpeg/h264-idct/replay.json
```

To generate new streams with the same inputs, pass `--encoder PATH` to `qualify`, using a build of FFmpeg with 8- and 10-bit libx264. The retained fixtures came from FFmpeg 7.1. The three-arm callback benchmark links its candidate through the real `H264DSPContext` adapter, including Core's view checks. It restores inputs outside the measured region, warms 8,192 calls and times batches of 128 indirect calls. The bench rotates row-zero offsets among 0, 4, 8 and 12 bytes within aligned storage. Those alignments are reconstructed because the capture records logical pixels and strides, without pointer addresses.

The full-decoder benchmark opens and warms one single-thread `AVCodecContext` per arm/sample. Its timer covers flush, packet submission, frame retrieval, delayed-frame drain, frame release, and a sample of each frame. The elementary stream is demuxed into retained packets before timing. File I/O, decoder setup, capture logging, byte-for-byte output verification and CLI startup are outside the timed interval.

## Packed-write selection

The original transform and its timing data remain at `fba61b1` and `c1f9a4d`. The follow-up tested two source changes with Core's checked packed writes from `d1d2fe3`. The full routine stores one truncated u16 per first-pass coefficient and clears four u64 words. The experimental DC routine read and wrote one u32 per four-pixel row. Both retained the original byte-view admission and refusal rules. [Three-arm raw observations](packed-row-experiment.json)

| Exploratory result | Candidate/original time, median [IQR] | Candidate/stock time, median [IQR] |
|---|---:|---:|
| Full callback | 0.889 [0.881, 0.962] | 4.710 [4.630, 5.590] |
| DC callback | 0.987 [0.951, 0.996] | 3.554 [3.468, 4.056] |
| Baseline decoder with both changes | 0.992 [0.990, 0.996] | 1.041 [1.034, 1.046] |
| High decoder with both changes | 0.994 [0.987, 1.002] | 1.008 [1.003, 1.016] |
| High 10 decoder with both changes | 1.004 [0.982, 1.029] | 0.999 [0.989, 1.020] |

Only the full change was selected. It makes the first-pass 16-bit narrowing explicit, removes the per-byte store and clear loop, and reduces the full routine's median paired time by 11.1%. The four-pixel DC code added unpack/clip/repack logic for a 1.3% median time reduction. The original DC source stays in use.

On M5, the full scalar checked body went from 366 static instructions to 339, with one halfword store per first-pass coefficient in place of separate low and high byte stores. Its shared public range/alias/result wrapper still has 67 instructions. The selected full body has no packed-vector arithmetic. FFmpeg's stock full routine uses a hand-written NEON transform and transpose. The mixed DC variant lowered the body's conditional branches from 19 to 7 but did not acquire a vector loop. These are observations from disassembly. The paired benchmark measures the effect of each compiled callback, including its checks and indirect call.

A fresh `nativeC` built from the Git snapshot `d1d2fe3` compiled the original, mixed and selected sources. For each, FFmpeg's pinned stock C object agreed on 4,708 guarded buffer cases and 35,891 captured real blocks, 12 invalid calls left both outputs intact, and 134 exact-allocation cases passed ASan/UBSan. All three profiles matched the stock decoder byte-for-byte over 48 frames apiece. The selected full export has the same ARM64 instructions as the measured mixed full export. The selected DC export has the same instructions as the original DC export. [Qualification and object comparisons](packed-selection-check.json)

## Selected decoder

A separate twelve-round experiment measured the actual selected binary against both stock and the original checked source. Every case used all six arm orders exactly twice. Each warmed arm/sample decoded the same 1,152 frames. The interval ran from 10:04:30.539 to 10:04:54.126 UTC on October 26, 2026. [Final three-arm rows](packed-selection-decoder.json)

| Profile | Stock frames/s | Original frames/s | Selected frames/s | Selected/original time, median [IQR] | Selected/stock time, median [IQR] |
|---|---:|---:|---:|---:|---:|
| Baseline | 9,982 | 9,520 | 9,668 | 0.9953 [0.9786, 1.0003] | 1.0471 [1.0355, 1.0694] |
| High | 8,337 | 8,182 | 8,122 | 0.9979 [0.9386, 1.0269] | 1.0276 [1.0172, 1.0427] |
| High 10 | 3,846 | 3,854 | 3,852 | 0.9958 [0.9830, 1.0201] | 0.9971 [0.9783, 1.0035] |

The selected full transform has a measurable callback gain. Each selected/original whole-decoder IQR includes 1.0. The data do not resolve a whole-decoder improvement on these profiles. Independent arm throughput medians and the median of paired time ratios summarize different quantities.

To repeat the release comparison, build two stock/opt-in trees with the same FFmpeg pin and `d1d2fe3` compiler, supplying `fba61b1` as the original Vive source and the selected source for the second tree. Run `h264_idct_bench.py qualify --build BUILD --work DIR` for each tree on the retained inputs. Pass the original directory's `bench-stock` and `bench-vive` and the selected directory's `bench-vive` as `--stock`, `--original` and `--selected` to `../../h264_idct_bench_release.py`. Its `--work` must name a qualified directory with the retained streams.
