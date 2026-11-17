# Selecting a transpose implementation

This four-arm comparison used FFmpeg n8.1.1’s registered `transpose` graph. The packed variant took 9.3–28.0% of the published checked implementation’s time across the twelve cases. Stock was faster for 1280×720 RGBA in both directions. The packed and stock RGB24 clockwise medians at that size were close, with a paired ratio of 1.001 and an interquartile range of 0.962–1.070.

The four arms were unmodified FFmpeg, the [published checked implementation](https://github.com/vive-code-lang/vive/tree/536fbd2974fa9a665ce9719927873809a018ca87/ports/ffmpeg/transpose), [rows.vive](rows.vive) and [packed.vive](packed.vive). The rows variant selects the pixel layout outside its inner pixel loop. Packed builds on rows and transfers complete squares with word operations. Partial tiles use the row path. The three checked clients share the same registered `vf_transpose.o`, FFmpeg archives and one-thread graph driver. Only the provider for `vive_transpose_slice` changes. [Actual compiler/link arguments and map excerpts](macos-arm64/provenance.json)

| Format | Input | Rotation | Stock ms | Baseline ms | Rows ms | Packed ms | Packed/stock (IQR) |
|---|---|---|---:|---:|---:|---:|---:|
| RGB24 | 321×183 | Clockwise | 0.029 | 0.090 | 0.048 | 0.019 | 0.662 (0.641–0.699) |
| RGB24 | 321×183 | Counterclockwise | 0.028 | 0.090 | 0.047 | 0.019 | 0.675 (0.666–0.692) |
| RGB24 | 1280×720 | Clockwise | 0.395 | 1.523 | 0.960 | 0.387 | 1.001 (0.962–1.070) |
| RGB24 | 1280×720 | Counterclockwise | 0.386 | 1.590 | 1.165 | 0.441 | 1.163 (1.102–1.274) |
| RGBA | 321×183 | Clockwise | 0.022 | 0.096 | 0.036 | 0.017 | 0.786 (0.755–0.869) |
| RGBA | 321×183 | Counterclockwise | 0.021 | 0.099 | 0.037 | 0.017 | 0.816 (0.788–0.915) |
| RGBA | 1280×720 | Clockwise | 0.289 | 1.437 | 0.738 | 0.381 | 1.269 (1.152–1.324) |
| RGBA | 1280×720 | Counterclockwise | 0.276 | 1.726 | 0.892 | 0.446 | 1.484 (1.325–1.600) |
| YUV420P | 321×183 | Clockwise | 0.021 | 0.119 | 0.045 | 0.010 | 0.502 (0.463–0.547) |
| YUV420P | 321×183 | Counterclockwise | 0.020 | 0.119 | 0.042 | 0.010 | 0.481 (0.452–0.489) |
| YUV420P | 1280×720 | Clockwise | 0.273 | 1.856 | 0.782 | 0.170 | 0.611 (0.595–0.658) |
| YUV420P | 1280×720 | Counterclockwise | 0.280 | 1.880 | 0.803 | 0.167 | 0.614 (0.572–0.648) |

The columns give median milliseconds per frame. The ratio uses paired elapsed times within each block, so it can differ from the ratio of the displayed medians. Each case had 12 complete four-arm blocks. Every arm occupied each position three times and immediately preceded every other arm three times. The registered graph used two resident input frames, one thread and 69 or five timed frames per process at 321×183 or 1280×720 respectively. The clock covers reference, filter dispatch, allocating and releasing the output, and the buffersink. Input initialization, graph startup and pixel validation occur outside the clock. [All 576 ordered observations](macos-arm64/samples.tsv) · [Per-arm times and paired intervals](macos-arm64/results.json)

The observed interval was 2026-10-26 21:35:02.864–21:35:14.220 UTC on a shared, unpinned 18-core Apple M5 Max running macOS 26.7.1. The one-minute load average rose from 13.07 to 13.30. The original [two-arm release comparison](../../BENCHMARK.md) remains a separate cohort. Compare the four arms within this run when estimating variant effects.

| Compiled checked worker | Mach-O file bytes | Text bytes | Other section bytes |
|---|---:|---:|---:|
| Published baseline | 2,424 | 1,756 | 96 |
| Rows | 2,864 | 2,196 | 96 |
| Packed | 5,768 | 4,804 | 224 |

These are the `cc -O3 -fPIC` worker objects, measured using file length and Apple `size`. The table excludes FFmpeg’s libraries and linked clients. The baseline source is pinned at `536fbd2974fa9a665ce9719927873809a018ca87`, the Core compiler/runtime at `fc5d5d5307b5efda65744ae73528238c06740a34`, and FFmpeg at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The measured builds used Apple Clang 21.0.0.

## Byte and behavior checks

Each timed client first passed the same independent coordinate and clock oracle over two distinct frames per cell, and all four produced the same 33,332,672 visible bytes. A separate build of each candidate produced byte-identical Vive source, generated C and native object. Its registered graph and FFmpeg command agreed with stock in 76 cases and passed the independent oracle in another 32 wide-format cases. Four incompatible pixel formats refused negotiation.

Ordinary and ASan/UBSan runs of each candidate passed 18,816 direct cases, 15 atomic refusals, four accepted shared-buffer layouts, and eight rejected plane views. Three injected slice failures each exited 183 with no output. Changing the source to perturb returned pixels changed all 323 expected bytes. Sanitizers covered the checked export, guard, frame adapter and fault/perturbation wrappers; the existing FFmpeg archives stayed in their ordinary release configuration.

Both candidates passed FFmpeg’s original `fate-filter-transpose` (50 frame records) and `fate-filter-pixfmts-transpose` (156 pixel-format records). The receipt includes each original FATE command and raw status, plus the case matrix. [Pre-timing four-arm admission](macos-arm64/admission.json) · [Independent registered, sanitizer and FATE receipts](macos-arm64/qualification.json)

## Replay

Use the [baseline build instructions](https://github.com/vive-code-lang/vive/blob/536fbd2974fa9a665ce9719927873809a018ca87/ports/ffmpeg/transpose/README.md) to prepare matching stock and checked FFmpeg trees. Keep the original baseline archive provider and its generated `transpose.c`. From a Vive checkout containing the baseline Git revision, set the two build directories, pinned nativeC, runtime headers and a fresh results directory. The driver reads the benchmark, baseline and both experimental sources from their published Git revisions.

```sh
runner=ports/ffmpeg/transpose/experiments/dispatch/compare.py
python3 "$runner" --stock "$STOCK_BUILD" --candidate "$CANDIDATE_BUILD" \
  --native-c "$NATIVE_C" --runtime "$CORE_RUNTIME" --out "$NEW_RESULTS"
```

The runner loads the original row and packed sources from `7caa2bb5b`. Their maintained Surface implementations share the opaque-pixel row copier in [row.vive](row.vive). This command performs only admission. The default baseline emitted C is `$CANDIDATE_BUILD/../link/transpose.c`. Pass `--baseline-c FILE` for a different builder layout. On an available timing host, repeating the command with `--measure` takes new observations using the same admitted executables. Use a fresh output directory for each cohort. This packet retains the original macOS records. The portable runner’s admission was independently replayed on macOS; Linux link tracing has separate code and has not been qualified on a full FFmpeg build in this study.
