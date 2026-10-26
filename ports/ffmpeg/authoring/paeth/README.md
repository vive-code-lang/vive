# Authoring a PNG Paeth scanline

Implement one PNG Paeth unfilter procedure. Its mutable `row` contains residual bytes. Its separate read-only `above` contains the previous reconstructed row. Both are valid, nonoverlapping host views of arbitrary alignment. On success replace all bytes of `row` with reconstructed bytes and return its length in `written`. Refuse before changing either `row` or `written` if the lengths differ or if `bpp` is outside 1 through 8. Empty matching rows succeed. The caller supplies valid result storage disjoint from both views.

At byte `i`, the candidates are the already reconstructed byte `left` at `i - bpp`, the byte `up` at `above[i]`, and the byte `corner` at `above[i - bpp]`. Missing left and corner bytes are zero. Compute `p = left + up - corner` with mathematical integers, then select the candidate closest to `p`, breaking ties in the order left, up, corner. The reconstructed byte is the low eight bits of the selected candidate plus the residual byte. Do not allocate memory.

Two independent authors receive this same task, one in C11 and one in Core Values, and submit before building or running tests. The Core author can consult the public instruction reference. Neither author sees the other submission, upstream implementation, production PNG port, or the grader. Preserve first submissions and count repairs separately. Report source tokens with `o200k_base` and `cl100k_base`, functional outcomes, and any diagnostics that caused repairs. This pilot concerns one row operation with a caller-supplied previous row. It does not measure the full PNG decoder or total model tokens.

## Results

| First submission | `o200k_base` | `cl100k_base` | Passed cases | Repairs |
|---|---:|---:|---:|---:|
| C11 | 275 | 272 | 333 plus all 16,777,216 predictor triples | 0 |
| Core | 358 | 352 | 333 plus all 16,777,216 predictor triples | 0 |

The frozen brief was committed at `bb40cec` and both original submissions at `be57056` before grading. Each compiled on its first attempt. Eighteen generated PNG files decoded with stock FFmpeg supplied rows across six 8- and 16-bit pixel formats. Each candidate passed 54 comparisons to those rows, 207 independently modeled rows and 72 clean refusals, across three pointer alignments. A separate exact-input test enumerated every possible left, upper and upper-left byte, including all tie cases. The compiler came from `c44f848`. [Exact measurements](first.json) · [C submission](first.c) · [Core submission](first.vive)

The Core author reported having to consult the syntax definitions for labels and local declarations, and having to spell a failure edge at each byte access despite an established row-length bound. The submission used squared distances to express the predictor using wrapping word arithmetic. The C author reported no friction. These are two authors’ accounts and source-token measurements on one task.

Run with a stock build of the pinned release that includes the PNG decoder, image2pipe demuxer and rawvideo output.

```sh
python3 ports/ffmpeg/authoring/paeth/grade.py --reference "$STOCK_FFMPEG" \
  --native-c "$VIVE_NATIVE_C" --compiler-revision "$VIVE_COMPILER_REVISION" \
  ports/ffmpeg/authoring/paeth/first.c ports/ffmpeg/authoring/paeth/first.vive
```
