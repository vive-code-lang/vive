# Standalone MJPEG/JPEG decoder

The checked decoder reads one 8-bit Huffman JPEG image and returns native full-range grayscale or 4:4:4, 4:2:2, or 4:2:0 YCbCr planes. It accepts baseline (SOF0), extended sequential (SOF1), and progressive (SOF2) frames. The stream supplies its Huffman and quantization tables. [JPEG specification, annexes B, C, F and G](https://www.w3.org/Graphics/JPEG/itu-t81.pdf) · [JFIF specification](https://www.w3.org/Graphics/JPEG/jfif.pdf)

```c
bool vive_mjpeg_info(const uint8_t *src, size_t n, uint64_t *width, uint64_t *height,
                     uint64_t *layout, uint64_t *pixel_bytes);
bool vive_mjpeg_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t capacity,
                       uint64_t *written, uint64_t *consumed);
```

`info` validates through the first scan header. Layouts 0–3 respectively denote `gray`, `yuvj444p`, `yuvj422p`, and `yuvj420p`. Decode writes tight planes in Y, Cb, Cr order, rounding each chroma dimension up independently. It consumes through the first EOI, so concatenated images can be read one at a time. A refusal preserves the scalar outputs and may leave a partially written destination. The pixels retain their coded orientation and full-range sample values. EXIF autorotation, upsampling, color management and RGB conversion belong to a subsequent image operation.

The public image command accepts a file or pipe and can also recognize JPEG by its contents.

```sh
vive-ffmpeg -f image2 -c:v mjpeg -i frame.jpg -pix_fmt yuvj420p -f rawvideo planes.bin
vive-ffmpeg -f image2pipe -i pipe:0 -pix_fmt gray -f rawvideo pipe:1
```

## Decoder and transform

The [header reader](header.vive) bounds segments and verifies canonical Huffman trees, table selectors, sampling factors and scan progression. [Entropy decoding](entropy.vive) handles differential DC values, AC runs, stuffed bytes, padding and restart markers. Sequential scans may contain one component or several, in scan order. [Progressive decoding](progressive.vive) keeps quantized blocks between spectral and successive-approximation scans. End-of-band runs carry across blocks within a restart interval. DC refinement appends a binary bit. AC refinement can insert a new signed coefficient or correct a previously transmitted magnitude. The [driver](mjpeg.vive) resets predictors at ordered restarts, crops padded MCU edges, applies each component’s quantization table, and returns complete native planes.

The public decoder reproduces the pinned AArch64 simple-IDCT with the integer weights, row narrowing, column bias and sample clipping expressed in checked Vive. The diagnostic `mjpeg_decode_scalar` export implements the scalar `-idct simple` variant, which has a shortcut for rows containing only a DC coefficient. Another diagnostic export, `mjpeg_decode_equation`, retains the Q15 separable cosine implementation. All three use the same entropy and scan machinery. The pinned stock front ends can select different integer transforms on other architectures. [Checked stock transform](stock_idct.vive) · [Checked equation transform](idct.vive)

The stock transform’s parameters and rounding rules come from FFmpeg’s simple IDCT and AArch64 NEON implementation, under LGPL-2.1-or-later. Copyright Michael Niedermayer, Mans Rullgard and Matthieu Bouron. [Upstream scalar source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/simple_idct_template.c) · [Upstream AArch64 source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/aarch64/simple_idct_neon.S) · [License](../upstream/licenses/COPYING.LGPLv2.1)

## Qualification

The [oracle](check.py) reconstructs known-coefficient images independently, encodes six images with both FFmpeg Huffman strategies, and checks three unmodified sequential JPEGs and five unmodified progressive Go regression images. The progressive fixtures cover EOB runs, DC and AC refinement, partial bands, byte stuffing, restart-marker wrap and DC-only images. Source revisions for the downloaded samples are recorded per image. JPEG external samples remain outside the repository. [Sequential fixture writer](jpeg_fixtures.py) · [Progressive fixture writer](progressive_fixtures.py) · [Go decoder tests at their pin](https://github.com/golang/go/blob/6885bad7dd86880be6929c02085e5c7a67ff2887/src/image/jpeg/reader_test.go)

The current run compared 29 frames and 3,547,365 native samples. The public transform matched stock auto at every sample. The scalar export matched stock `-idct simple` at every sample. The two stock modes differed at 3,653 samples. The equation export differed from stock auto at 89,556 samples, each by one level. Against the independent ideal for 14,167 known samples, it differed at six samples, each by one. The 33 malformed paths exercise marker lengths, Huffman and quantization tables, spectral ordering, first and refinement scans, end-of-band run bounds, restart sequence and output publication. Each public decode, including a one-byte-short destination per accepted image, was replayed with AddressSanitizer and UndefinedBehaviorSanitizer. [Current results](results.json)

```sh
python3 ports/ffmpeg/mjpeg/check.py \
  --native-c .research-cache/ffmpeg/png-samples-fc5d5d53/core/.lake/build/bin/nativeC \
  --compiler-revision fc5d5d5307b5efda65744ae73528238c06740a34 \
  --stock-build .research-cache/ffmpeg/vive-media-img2dec-close-builtin/stock \
  --samples .research-cache/ffmpeg/mjpeg-qa --fetch-samples --sanitize \
  --cli "$VIVE_JPEG_PROGRAM" --historical-cli "$VIVE_SEQUENTIAL_PROGRAM" \
  --report /tmp/mjpeg-results.json
```

The CLI check uses the forced decoder with a file and auto-detection with stdin and stdout. It also checks JPEG passed as PNG, PGM passed as JPEG, unsupported output conversion, and a truncated image. The historical binary at `61d3df381b031bcc31e315f603492cdc68ea4e71` publishes the original equation-based sequential result and refuses progressive scans. Its earlier standalone qualification found 86,388 one-level differences across 3,369,732 stock samples. [Historical sequential receipt](sequential-results.json) · [Historical codec revision](https://github.com/vive-code-lang/vive/tree/61d3df381b031bcc31e315f603492cdc68ea4e71/ports/ffmpeg/mjpeg)

The admitted images have 8-bit samples, standard gray or Y/Cb/Cr frame component IDs, and known image height. Eight-bit SOF1 accepts 16-bit quantization tables. The decoder currently excludes arithmetic and lossless coding, 12-bit samples, abbreviated streams with implicit Huffman tables, deferred DNL height, and Adobe RGB, CMYK or YCCK color interpretations.
