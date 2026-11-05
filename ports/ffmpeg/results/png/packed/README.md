# Packed PNG scanline reconstruction

On an Apple M5 Max, the registered decoder took 0.491 ms for the repeating
512 × 384 ordinary image, down from 1.001 ms with the original Vive worker.
Stock FFmpeg took 0.402 ms. The median of the twelve within-block ratios to
stock fell from 2.483× to 1.217×. Each of the six possible stock/original/
selected execution orders occurred twice per image. FFmpeg, zlib, the packets,
and the expected RGBA bytes were identical within a block. The raw data
label the selected worker `candidate`.
[All 288 measured samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/png/packed/registered-arm64/timings.tsv) · [Paired summaries](registered-arm64/summary.tsv) · [Host and packet controls](registered-arm64/metadata.json).

| RGBA8 content | Frame size | M5 ordinary | M5 Adam7 | Xeon ordinary | Xeon Adam7 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Noisy reference | 128 × 96 | 1.019× | 1.015× | 0.965× | 0.999× |
| Noisy reference | 512 × 384 | 1.031× | 1.016× | 1.021× | 0.998× |
| Repeating colors | 128 × 96 | 1.141× | 1.006× | 1.116× | 0.982× |
| Repeating colors | 512 × 384 | 1.217× | 1.029× | 1.130× | 0.990× |

The table gives selected/stock decoder time. The Xeon 8573C used logical CPU
55 with its sibling idle for twelve balanced pairs per cell. All four noisy
Xeon order-statistic intervals include 1.0. The stock and selected Linux
release builds used Clang 18.1.3. [Linux raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/png/packed/registered-x86_64/timings.tsv) ·
[Linux paired summaries](registered-x86_64/summary.tsv) · [First two M5 baseline cohorts](../README.md).

## Why the repeating image changed more

The original worker scanned one byte lane at a time and tested the row’s
filter for each byte. The selected worker uses a checked identity map for
None, packed eight-byte additions for Up and a byte-lane prefix sum for Sub.
Average and Paeth process four independent bytes together on whole pixels
with four or eight bytes per pixel. Other widths and partial pixels use
checked scalar predictors. Adam7 uses its previous row as the output: each
four-byte group retains the old upper-left before overwriting it. The public
signatures and FFmpeg adapter are unchanged.

The paired row profiles call stock FFmpeg’s actual `ff_png_filter_row`
alongside the Vive export on the same 384 ordinary rows. The M5 pointers
matched upstream NEON Up and Paeth. Xeon matched SSE2 Up and SSSE3 Paeth.
Both builds and each warmed zlib path reconstructed every input byte before
timing. The two Apple cohorts estimated 0.77 ms of row work for the original
Vive implementation versus 0.28 ms for the selected version and roughly
0.20 ms for stock. Separately, warmed zlib took 0.180–0.184 ms on the repeating
image, versus 1.567–1.578 ms on the noisy image. The grouped row measurements
and warmed inflate replays use different loops from complete AVCodec decoding;
they cannot be added to obtain per-stage production timing.
[Filter and inflate medians](rows/summary.tsv) · [Dispatch and 12 allocation-guarded inflate replays](rows/controls.json).

Paeth explains the largest remaining absolute row gap on these images. Its
numerical rule can be expressed with `lo=min(a,b)` and `hi=max(a,b)`, where
`a`, `b`, and `c` are the left, upper, and upper-left bytes. Choose `lo` when
`3*c >= a+b+hi`, `hi` when `3*c <= a+b+lo`, and `c` otherwise. The two
thresholds follow from the midpoint between each endpoint and `c`. Equality
prefers the endpoint, as required by the PNG predictor. The implementation
widens four bytes into independent 16-bit fields before applying those
comparisons.

## Qualification

On both hosts the actual public export matched every one of the 16,777,216
Paeth triples and 65,536 Average pairs at **each** of four and eight bytes per
pixel. Each host also checked 5,000 randomized predictor rows and 4,559 general
direct calls, including 4,080 partial-width/longer-view cases and 17 unchanged-
destination refusals. The three upstream FATE targets, 39 cross-decoded FATE
frames, 41 independent PNG/APNG files, four false/short hook controls and two
invalid-wire-filter controls passed in the stock/checked/sanitized comparisons.
The Linux release used Clang and the Linux sanitizer run used GCC 13.3.
[macOS result](macos-arm64.json) · [Linux result](linux-x86_64.json).

Re-exporting the selected public functions on macOS and Linux produced exactly
the C that was qualified. Apple arm64 disassembly from the source selected
for release also matched the timed objects. FFmpeg’s calling object and its
stock ARM PNG DSP objects were byte-identical between the original and
selected checked builds. [Code generation comparison](codegen.json).

## Reproduce the comparison

Build stock and selected FFmpeg as described in the [port instructions](../../../upstream/png.md).
To rebuild the original checked archive in a separate directory, extract its
Vive source from the frozen revision:

```sh
cache=.research-cache/ffmpeg
git show 9126ce2:ports/ffmpeg/png.vive > "$cache/png-original.vive"
python3 ports/ffmpeg/upstream/png_build.py --mode vive \
  --source "$cache/png-original.vive" --out "$cache/png-original"
python3 ports/ffmpeg/upstream/png_compare.py \
  --stock "$cache/png-packed/stock" --original "$cache/png-original/vive" \
  --candidate "$cache/png-packed/vive" --work "$cache/png-compare-inputs" \
  --out "$cache/png-compare-results" --condition "Record the CPU and concurrent work"
python3 ports/ffmpeg/upstream/png_profile.py \
  --stock-build "$cache/png-packed/stock" --vive-archive "$cache/png-packed/link/libvive_png.a" \
  --inputs "$cache/png-compare-inputs" --work "$cache/png-row-profile"
```

For the original row profile, point `--vive-archive` at
`$cache/png-original/link/libvive_png.a` and choose a separate work directory.
The [arm64 original](rows/arm64-original.tsv), [arm64 selected](rows/arm64-selected.tsv),
[x86-64 original](rows/x86_64-original.tsv) and [x86-64 selected](rows/x86_64-selected.tsv)
files retain every row/inflate timing observation.
