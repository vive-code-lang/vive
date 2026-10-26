# Standalone MJPEG/JPEG decoder

The checked decoder reads individual 8-bit sequential Huffman JPEG images (SOF0 or SOF1). It returns full-range native grayscale, 4:4:4, 4:2:2 or 4:2:0 YCbCr planes. The stream supplies the quantization and Huffman tables. An interleaved scan, several component scans, or a combination may cover a frame. Components may appear in a different order in the scan. [JPEG specification, annexes B, C and F](https://www.w3.org/Graphics/JPEG/itu-t81.pdf) · [JFIF specification](https://www.w3.org/Graphics/JPEG/jfif.pdf)

[header.vive](header.vive) checks marker extents, table descriptions, sampling factors and scan selectors. [entropy.vive](entropy.vive) decodes canonical Huffman codes, differential DC values, AC runs, stuffed bytes and restart padding. [idct.vive](idct.vive) computes the two-dimensional inverse DCT with a signed Q15 cosine basis and one rounding step. [mjpeg.vive](mjpeg.vive) walks MCUs, resets predictors at numbered restart markers, crops padded blocks, and publishes the first EOI offset. All codec operations use checked Vive. The ordinary C export owns temporary storage through the Core runtime.

```c
bool vive_mjpeg_info(const uint8_t *src, size_t n, uint64_t *width, uint64_t *height,
                     uint64_t *layout, uint64_t *pixel_bytes);
bool vive_mjpeg_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t capacity,
                       uint64_t *written, uint64_t *consumed);
```

`info` validates through the first scan header. Layouts 0–3 respectively denote `gray`, `yuvj444p`, `yuvj422p`, and `yuvj420p`. Decode writes tight planes in Y, Cb, Cr order. Each chroma dimension rounds up independently. It consumes the first complete image, including EOI. On failure the scalar results retain their original values. The caller may discard a partially written destination. The output preserves coded orientation and sample range. Color management, EXIF autorotation, upsampling and RGB conversion are outside these exports.

## Sequential qualification

The [oracle](check.py) writes ten independent images with known frequency coefficients. It constructs its own canonical Huffman tables and evaluates the floating-point inverse DCT equation. It also encodes six raw images with the pinned stock MJPEG encoder under its default and optimal Huffman strategies, then decodes all admitted images with stock FFmpeg. Three external JPEGs are fetched by source revision without being added to this repository. They include libjpeg-turbo’s two 227×149 regression images and the 1200×1800 EXIF orientation photograph used by FFmpeg’s FATE recipe. Stock autorotation is explicitly disabled for the native-plane comparison. [Independent JPEG writer](jpeg_fixtures.py) · [FFmpeg FATE recipe at the pin](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/image.mak)

```sh
python3 ports/ffmpeg/mjpeg/check.py \
  --native-c .research-cache/ffmpeg/png-samples-fc5d5d53/core/.lake/build/bin/nativeC \
  --compiler-revision fc5d5d5307b5efda65744ae73528238c06740a34 \
  --stock-build .research-cache/ffmpeg/vive-media-img2dec-close-builtin/stock \
  --samples .research-cache/ffmpeg/mjpeg-qa --fetch-samples \
  --report /tmp/mjpeg-results.json
```

Across 19 sequential JPEGs, 86,388 of 3,369,732 native samples differed from stock, each by one level. The known-coefficient images differed from the mathematical reference at one sample, also by one level. The 21 refusal probes cover damaged markers, an oversubscribed Huffman tree, bad stuffing/padding, missing and out-of-order restart markers, invalid scan geometry and unknown table or component selectors. Encoded byte counts, per-frame errors and actual stock color range are in the [sequential receipt](sequential-results.json).

The sequential profile accepts standard grayscale or Y/Cb/Cr component IDs in frame order. It accepts 16-bit quantization tables in 8-bit SOF1. Progressive, arithmetic, lossless, 12-bit samples, abbreviated streams lacking Huffman tables, explicit Adobe RGB/CMYK/YCCK and a deferred DNL height fall outside this checkpoint.
