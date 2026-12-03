# The public BMP encoder on original FFmpeg inputs

The public encoder maps each complete PAL8 word to little-endian BGR0, including unused palette entries. If either view is short it writes the entries that fit and refuses. Pixel rows write the zero to three bytes required for BMP alignment after copying and any 16-bit byte swap. A caller with a wider stride uses the existing fill operation. [Encoder change](https://github.com/vive-code-lang/vive/commit/04217b4d5) · [Exact padding suffix](https://github.com/vive-code-lang/vive/commit/d2131311c)

## Registered runtime

On a Xeon Platinum 8573C the complete checked PAL8 encoder took about 45% less time than its parent and ran within 3% of stock FFmpeg in all four paired windows. RLE4 and RLE8 name the original decoded input images. Encoding produced ordinary PAL8 BMP packets. Each cell gives final/prior elapsed time in two eight-round windows. Lower is faster.

| Original input | FFmpeg Git source | FFmpeg release source | Final / stock across four windows |
| --- | ---: | ---: | ---: |
| RLE4 PAL8, 127 × 64 | 0.545 / 0.550 | 0.548 / 0.544 | 0.991–1.016 |
| RLE8 PAL8, 127 × 64 | 0.552 / 0.552 | 0.550 / 0.546 | 0.989–1.026 |
| BGR24, 641 × 361 | 1.003 / 0.947 | 0.989 / 1.058 | 0.954–1.039 |

The BGR24 result varied in both directions. An independent release-build comparison used 18 counterbalanced blocks per seed on nine input/width combinations. For the three held-out PAL8 widths (128, 129 and 130), final/prior was 0.578–0.597. At BGR24 width 641 it was 0.990 / 1.004. At held-out width 642 it was 1.053 / 1.051. The 642-pixel cost remains visible. Across all PAL8 widths and both seeds, writing the exact padding suffix was faster than clearing an overlapping final word before the copy. [Original resident client and prepared jobs](../../studies/ffmpeg/reservation_products/images/bmp/README.md)

The registered runs used Clang 18.1.3 on Linux, one decoder or encoder thread, and CPU 12 for timing. The Git and official release distributions both implement FFmpeg 8.1.1. Each invocation timed the original AVCodec send/receive operation. Full file and pipe qualification compared bytes separately. All 44 input/role/transport/origin groups matched stock through prior, final caller-local and final separate-library providers. Another 96 full-packet cases covered all twelve public pixel formats, four sizes and both distributions. Callgrind observed the checked encoder, palette helper and row helper 256 times for each PAL8 stream and twelve times for the BGR24 stream in each external registration. [Registration harness](../../studies/ffmpeg/reservation_products/images/bmp/callbacks.py)

## What the public helper promises

The historical R24 map rejects a short palette before writing anything. Importing it verbatim changed 480 public refusal outputs. For example, one four-byte source entry and a 58-byte packet must write that entry at offset 54 and then refuse. The native binding test keeps both source- and destination-limited cases in both byte orders. A separate trial that narrowed the destination of an odd 16-bit swap also changed 524 public outcomes. We retained the existing swap geometry. [Binding tests](https://github.com/vive-code-lang/vive/blob/d2131311c72e8bf040b0629a8b11b5957d6e589a/ports/ffmpeg/tests/bindings/bmp_encode.py)

The final exports matched their parent on all 2,394 direct palette cases and 28,600 row cases, including 14,868 row refusals. Independent wire construction agreed on 912 native palettes and 9,080 row encodings. The source-plane split, both pitch signs, neighboring padding widths and untouched destination bytes were checked.

## Where the compiler still differs

The shipping public map emits vector loads, channel masks or shuffles, and stores on M5 Max and Xeon. On full inputs the two seeds measured 0.049–0.052 ns per palette word on M5 across byte orders. Xeon took 0.066–0.074 ns per word. The 641 × 8 direct row helper was within 2% of the native Rust and C++ controls on both CPUs. The public palette comparison uses the original valid timed inputs and grades its different short-input behavior separately, as described above.

The original fixed-window microbenchmark also ran unchanged. A diagnostic gave its point function an unused empty byte view. That selects the checked map frontend’s existing typed read/write path. On M5 its paired time ratio to the original was 1.003 / 0.997. On Xeon it was 0.911 / 0.907. Both forms retained the original fixed-window refusals. This leaves a generic frontend question about preserving element width across maps, with a useful case on Xeon. Attributing that difference to the checked instructions requires holding native layout constant. [Map construction](../../../core/Vive/Core/ByteMap.lean) · [Checked-map issue](https://github.com/vive-code-lang/vive/issues/227)

The direct clocks used Apple Clang 21 on M5, Clang 18.1.3 on Xeon, rustc 1.88.0 on both, native CPU flags, 24 paired blocks and two seeds (143063 and 7112026). Restore the original and held-out samples, rejected source trials, registered callback counts and disassembly with `python3 scripts/artifacts.py restore ffmpeg-bmp-public-encoder --from release`. [Raw qualification](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/ffmpeg-bmp-public-encoder-20261106.tar.gz)
