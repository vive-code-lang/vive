# Original registered PNG decoder results

This page records the original worker at `9126ce2`. For the version selected
for release, see the [packed worker, paired measurements and row diagnostics](packed/README.md).

The macOS correctness run compared 41 generated PNG/APNG streams with their
original pixels and cross-decoded 39 upstream FATE frames. Ordinary and Adam7
rows exercised all five filter types and byte strides of 1, 2, 3, 4, 6 and 8.
[Build steps and boundaries](../../upstream/png.md) · [macOS arm64 receipt](scanlines.json).

## Apple M5 Max decoder timing

Each cell has 12 stock/checked pairs. Six pairs ran stock first and six ran
Vive first, interleaved in a fixed randomized schedule. The stock and checked
decoders received identical PNG packets. Each driver checked every decoded
RGBA byte, warmed the single-threaded decoder three times, then timed packet
submission, frame receipt and release. Allocation of the input packet, file I/O,
decoder setup and byte comparisons took place outside the timer. Both builds
use the same upstream zlib decoder.

The table reports the median of the twelve within-pair checked/stock duration
ratios. Values above 1 mean the checked build took longer. The measurement
used FFmpeg 8.1.1, Apple Clang 21, unrestricted CPU affinity, and PNG source
at Vive commit `9126ce2`. A concurrent local Lean regression was stopped and
the team held builds during this run. [Raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/png/timing-arm64/timings.tsv) ·
[Per-build times and paired ratios](timing-arm64/summary.tsv) ·
[Packets, filter counts, flags and host conditions](timing-arm64/metadata.json).

| RGBA8 image | Frame size | Ordinary rows | Adam7 |
| --- | ---: | ---: | ---: |
| Noisy reference | 128 × 96 | 1.247× | 1.128× |
| Noisy reference | 512 × 384 | 1.361× | 1.150× |
| Repeating colors | 128 × 96 | 1.853× | 1.242× |
| Repeating colors | 512 × 384 | 2.491× | 1.294× |

The largest gap was on the repeating 512 × 384 image with ordinary rows.
Stock took 0.400 ms and Vive took 0.995 ms per frame. The same pixels encoded
as Adam7 took 2.052 ms and 2.658 ms, respectively. For the noisy image of
that size the input packet grew from 6,393 to 446,034 bytes for ordinary rows,
and from 8,599 to 506,378 for Adam7. Consequently, the table reflects different
amounts of zlib work as well as pass reconstruction. Each row or pass rotates
the five filter types; the run measures their combined decoder cost.

An earlier campaign had one concurrent CPU-bound reference regression. Its
complete observations are retained separately as a diagnostic. The source,
packets, filter histograms, iteration counts and execution order matched
across the two runs. [Diagnostic metadata](timing-arm64-active-reference/metadata.json) ·
[Diagnostic raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/png/timing-arm64-active-reference/timings.tsv).

To repeat this historical comparison, first build the original worker using
the [source-selection command](packed/README.md). Pass its build directory to
the timing driver:

```sh
python3 ports/ffmpeg/upstream/png_timing.py \
  --stock-build .research-cache/ffmpeg/png-packed/stock \
  --vive-build .research-cache/ffmpeg/png-original/vive \
  --work .research-cache/ffmpeg/png-timing-inputs \
  --out .research-cache/ffmpeg/png-timing-result \
  --source-revision 9126ce2526687322dfa884fd8fd7c835d8ee3904
```
