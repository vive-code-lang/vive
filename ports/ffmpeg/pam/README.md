# PAM (P7)

The registered FFmpeg PAM encoder and decoder use Surface for P7 headers and rasters. They preserve FFmpeg’s tuple and MAXVAL rules. The standalone API below provides its stricter single-image interface. [Registered codecs and differential tests](../pnm/README.md#registered-ffmpeg-codecs)

The checked codec reads and writes one Netpbm PAM image.

The caller supplies nonoverlapping input and output buffers. Header parsing, size checks, sample conversion, monochrome packing and header generation are in [pam.vive](pam.vive). The PNM family shares [token scanning and decimal I/O](../pnm/text.vive). The codec has no native callbacks. [Netpbm PAM specification](https://netpbm.sourceforge.net/doc/pam.html)

| DEPTH | Tuple | MAXVAL up to 255 | MAXVAL 256–65535 |
|---:|---|---|---|
| 1 | GRAYSCALE; BLACKANDWHITE when MAXVAL is 1 | `monob` at 1, otherwise `gray` | `gray16be` |
| 2 | GRAYSCALE_ALPHA; BLACKANDWHITE_ALPHA when MAXVAL is 1 | `ya8` | `ya16be` |
| 3 | RGB | `rgb24` | `rgb48be` |
| 4 | RGB_ALPHA | `rgba` | `rgba64be` |

The decoder accepts MAXVAL 1–65535. The encoder emits the canonical FFmpeg packet for each of the nine raw formats. It takes MAXVAL 1 for `monob`, 255 for eight-bit gray or color, and 65535 for sixteen-bit. Raster channels are interleaved. The raw `monob` view starts each row on a byte boundary, with the leftmost pixel in the most significant bit. The PAM raster stores one whole byte per monochrome pixel. Input padding bits are ignored on encode and zero on decode.

## Callable interface

`nativeC export` maps the three checked entry points to these C signatures.

```c
bool vive_pam_info(const uint8_t *src, size_t n, uint64_t *width,
                   uint64_t *height, uint64_t *depth, uint64_t *maxval,
                   uint64_t *raster_at, uint64_t *pixel_bytes, uint64_t *consumed);
bool vive_pam_decode(const uint8_t *src, size_t n, uint8_t *dst,
                     size_t capacity, uint64_t *written);
bool vive_pam_encode(const uint8_t *src, size_t n, uint8_t *dst, size_t capacity,
                     uint64_t width, uint64_t height, uint64_t depth,
                     uint64_t maxval, uint64_t *written);
```

`info` validates the header and the complete raster extent. `raster_at` is the offset of the first raster byte, `pixel_bytes` is the tight decoded size, and `consumed` points just past the first image. A caller reading concatenated PAM images can resume at `consumed`. Decode also validates every sample against MAXVAL. A refused operation preserves scalar outputs and can leave a prefix in the destination buffer.

## Pixel and header behavior

Eight-bit grayscale and RGB use the pinned decoder’s fixed-point normalization. Eight-bit gray-alpha and RGBA copy every component unchanged, including when MAXVAL is less than 255. All sixteen-bit layouts use the pinned normalization and return big-endian words. For example, the maximum grayscale sample for MAXVAL 254 or 65534 rounds one above the storage range and wraps to zero. The oracle checks these cases against stock and against independent arithmetic. [FFmpeg decoder at the upstream pin](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pnmdec.c)

Each required numeric field occurs once, with a positive decimal value. A single standard visual tuple must match its depth and maximum. The decoder accepts reordered fields, blank lines, comments, and FFmpeg’s historic `TUPLETYPE` spelling. General arbitrary tuples and missing tuple types have no public pixel layout here. The decoder consumes through the LF at the end of the `ENDHDR` line, including after trailing horizontal whitespace, a CR, or an inline comment. Every following byte belongs to the raster. In contrast, pinned stock consumes only its first delimiter after `ENDHDR`, recognizes four kinds of whitespace, and accepts some malformed numeric fields and illegal samples. The receipt records the resulting stock pixels and status for each boundary case. [Netpbm PAM header](https://netpbm.sourceforge.net/doc/pam.html) · [Netpbm PNM whitespace and comments](https://netpbm.sourceforge.net/doc/pbm.html) · [Pinned FFmpeg header reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pnm.c)

## Stock comparison

[check.py](check.py) builds the exported checked source, generates its packets and sample arrays, runs stock FFmpeg against the encoded and decoded images, and asks stock ffprobe for the pixel layout and dimensions. Input and output bounds, concatenated image extents, sample limits and scalar publication are exercised on the same source. [Recorded results](results.json)

```sh
rev=fc5d5d5307b5efda65744ae73528238c06740a34
python3 ports/ffmpeg/pam/check.py \
  --native-c .research-cache/ffmpeg/png-samples-fc5d5d53/core/.lake/build/bin/nativeC \
  --compiler-revision "$rev" \
  --stock-build .research-cache/ffmpeg/vive-media-img2dec-close-builtin/stock \
  --report /tmp/pam-results.json
```

The recorded run checked 46 decoded rasters with stock, 14 exact stock encoder packets, 10 header forms, nine first-raster-byte values, 31 malformed or unsupported packets and eight invalid encoder argument combinations. Stock was FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.
