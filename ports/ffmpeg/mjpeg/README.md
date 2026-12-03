# JPEG codecs

The registered FFmpeg codecs and the standalone pixel decoder share Surface algorithms for marker search, coefficients, prediction and color conversion. The registered codecs retain FFmpeg's packet, frame, threading and hardware callback interfaces. The combined media build selects registered providers. The standalone entry point below returns decoded planes to its caller. [Paired build](../upstream/media.md#build-and-compare)

| Registered path | Surface implementation |
| --- | --- |
| Decoder setup and packet dispatch | [Streaming parser](parser), [Huffman tables and lifecycle](lifecycle), [marker loop and field delivery](packet), [SOF](frame_header), [SOS](scan_header), [APP and COM](metadata) |
| DCT and lossless decoding | [Coefficient readers](coefficients), [scan and block traversal](dct_scan), [lossless RGB and planar scans](lossless_scan), [frame output](frame_output) |
| JPEG-LS | [Image and extension decoding](jpegls_decode), [packet encoding](jpegls_encode) |
| Container-specific decoding | [MJPEG-B and Media 100](mjpegb), [MxPEG](mxpeg), [SMV frame splitting](smv) |
| JPEG encoding | [MJPEG and AMV](dct_encode), [predictive lossless JPEG](lossless_encode), [shared headers and entropy writer](writer) |

JPEG shares [frame buffering](../parser_combine), [forward DCT](../fdctdsp), [inverse DCT](../idctdsp), [reference-tile copying](../hpel) and the [output bit cursor](../avcodec/put_bits.vive) with other codecs. FFmpeg's ABI adapters bind those Surface procedures to the configured callback tables and packet buffers.

## Compare registered packet handling

From the repository root, set `OUT` to the paired build directory with the MJPEG packet provider enabled. Supply your own grayscale JPEG, progressive JPEG and JPEG-LS images. The probe feeds them to the libavcodec callback and exercises truncated and concatenated packets, marker errors, two-field output and hardware callback failures. [Packet probe](packet/README.md)

```sh
work=$(mktemp -d)
python3 ports/ffmpeg/mjpeg/packet/check.py --stock "$OUT/stock" --vive "$OUT/vive" \
  --work "$work" gray.jpg progressive.jpg lossless.jls
```

## Standalone pixel decoder

The standalone path reads a single Huffman JPEG with known height and distinct component identifiers. It accepts eight-bit baseline (SOF0), eight- and twelve-bit extended sequential (SOF1) and progressive (SOF2), and two- through sixteen-bit predictive lossless (SOF3) frames. It uses the standard Huffman tables for abbreviated eight-bit MJPEG, and accepts 16-bit quantization tables for SOF1 and SOF2. Arithmetic and hierarchical coding, deferred DNL height, DNG Bayer, high-depth 4:4:0 or 4:1:1, and four-component 4:2:2 are outside this profile.

Set `app` to the standalone executable. Request the input’s native pixel layout. For a full-range 4:2:0 image, the first command below writes the three tightly packed planes. For a grayscale JPEG, the second command detects the codec from the bytes on standard input. [Standalone build](../README.md#build-and-run)

```sh
app=.research-cache/ffmpeg/vive/vive-ffmpeg
work=$(mktemp -d)
"$app" -f image2 -c:v mjpeg -i frame.jpg -pix_fmt yuvj420p -f rawvideo "$work/planes.bin"
"$app" -f image2pipe -i pipe:0 -pix_fmt gray -f rawvideo pipe:1 < gray.jpg > "$work/gray.bin"
```

### Read planes through the C API

Call `vive_mjpeg_info` with the image bytes. It reads through the first scan header to determine the geometry, layout and required capacity. Allocate `pixel_bytes` bytes and call `vive_mjpeg_decode` to decode the image. A successful call reports `written` destination bytes and `consumed` input bytes through the first end-of-image marker, so a caller can advance to the next concatenated image. On refusal, the scalar outputs keep their original values and the destination may contain a partial image. [Decoder](mjpeg.vive)

```c
bool vive_mjpeg_info(const uint8_t *src, size_t n, uint64_t *width, uint64_t *height,
                     uint64_t *layout, uint64_t *pixel_bytes);
bool vive_mjpeg_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t capacity,
                       uint64_t *written, uint64_t *consumed);
```

| Layout ID | Native format in ID order |
| --- | --- |
| 0–3 | `gray`, `yuvj444p`, `yuvj422p`, `yuvj420p` |
| 4–7 | `gray16le`, `yuv444p16le`, `yuv422p16le`, `yuv420p16le` |
| 8–11 | `bgr24`, `abgr`, `bgr48le`, `rgba64le` |
| 12–15 | `gbrp`, `gbrp16le`, `gbrap`, `yuva444p` |
| 16–17 | `yuvj440p`, `yuvj411p` |
| 18–22 | `yuv444p`, `yuv422p`, `yuv420p`, `yuv440p`, `yuv411p` |
| 23–25 | `yuva420p`, `yuva444p16le`, `yuva420p16le` |

The decoder writes tight planes, rounding each chroma dimension up independently. Twelve-bit DCT samples occupy bits 15–4 before fourth-plane enlargement. Packed lossless samples use the low-order bits of each channel. The nine-bit reversible color transform yields eight bits per channel. The sixteen-bit GBR view follows stock’s coded component order. A `CS=ITU601` comment before SOF selects the limited-range layout and retains the component values. The output retains the coded orientation. Apply EXIF rotation, upsampling or color management to the returned pixels in a separate image operation.

Eight-bit Adobe CMYK and YCCK paths fold black into color and write opaque alpha. For ordinary four-component YUVA the fourth plane carries alpha, including layout 15 when the input identifiers select YUVA. Twelve-bit four-component DCT with full-resolution alpha retains each sample in bits 15–4, including for CMYK and YCCK. The qualification section below covers subsampled fourth planes.

## Decoder and transform

| Stage | Work |
| --- | --- |
| Headers | The reader bounds segments, validates Huffman trees, selectors, sampling and scan progression, and checks the minimum entropy size for the geometry. Each DHT replaces its named table. [Header reader](header.vive) · [Annex K defaults](default_huffman.vive) |
| DCT scans | Sequential scans carry differential DC values and AC runs. Progressive scans retain quantized blocks across spectral bands and successive refinements. Restart markers reset predictors and end-of-band state. [Entropy](entropy.vive) · [Progressive scans](progressive.vive) |
| Transform | The compiler target selects the checked simple-IDCT used by stock on AArch64 or x86-64. The target changes constants, narrowing, bias and rounding. Other architectures select the scalar transform and need their own comparison. Diagnostic exports provide scalar simple-IDCT and a Q15 cosine transform. [Target selection](jpeg_target.py) · [Stock transform](stock_idct.vive) · [Equation transform](idct.vive) |
| Lossless | The decoder reconstructs samples with the seven Annex H predictors, point transforms and row restarts. It keeps one component row and the current vertical sampling group for prediction. [Decoder](lossless.vive) · [Fixture encoder](lossless_fixtures.py) |
| Color and output | The Adobe path resolves component order from identifiers and APP14, then interpolates subsampled chroma horizontally and vertically. The driver crops padded edges. [Adobe transforms](adobe.vive) · [Driver](mjpeg.vive) |

The color arithmetic follows FFmpeg’s `mjpegdec.c`, copyright Fabrice Bellard, Alex Beregszaszi and Michael Niedermayer, LGPL-2.1-or-later. [Pinned native color processing](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/mjpegdec.c) · [JPEG specification](https://www.w3.org/Graphics/JPEG/itu-t81.pdf) · [JFIF specification](https://www.w3.org/Graphics/JPEG/jfif.pdf)

The stock transform’s parameters and rounding rules come from FFmpeg’s simple IDCT, AArch64 NEON and x86 SSE2/AVX implementations, under LGPL-2.1-or-later. Copyright Michael Niedermayer, Mans Rullgard, Matthieu Bouron and Ronald S. Bultje. [Upstream scalar source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/simple_idct_template.c) · [Upstream AArch64 source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/aarch64/simple_idct_neon.S) · [x86 parameters](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/x86/simple_idct10.asm) · [x86 integer operations](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/x86/simple_idct10_template.asm) · [License](../upstream/licenses/COPYING.LGPLv2.1)

## Qualification

From the repository root, supply `$OUT/stock` from the built-in FFmpeg profile. This command compiles the direct API with the local `nativeC`, fetches the pinned external samples into scratch, runs the fixtures and sanitizers, and records the selected target and transform. Pass `--compiler-revision SHA` to record the revision used to build `nativeC`. [Checker](check.py) · [Built-in build](../upstream/media.md#build-and-compare)

```sh
work=$(mktemp -d)
python3 ports/ffmpeg/mjpeg/check.py --stock-build "$OUT/stock" \
  --samples "$work/samples" --fetch-samples --sanitize --report "$work/mjpeg-results.json"
```

| Additional comparison | Arguments |
| --- | --- |
| Forced file input and automatic pipe detection | `--cli "$app"`. Add `--sanitized-cli PATH` to replay against the instrumented standalone command. |
| Independent prediction and four-component color | `--djpeg PATH --cjpeg PATH --libjpeg-build DIR` with the `djpeg-static` and `cjpeg-static` programs and the build containing `libjpeg.a`. Configure the pinned CMake source with `-DWITH_SIMD=OFF -DWITH_TURBOJPEG=OFF -DENABLE_SHARED=OFF`. [libjpeg-turbo source](https://github.com/libjpeg-turbo/libjpeg-turbo/tree/4e151a4ad91001b3aa8c2ece2205c15f487ce320) |
| Original sequential cosine implementation | `--historical-cli PATH` with the binary from `61d3df38`. [Sequential receipt](sequential-results.json) |

### Interpret the receipts

The retained macOS comparison matched 147 independently decoded images against stock across 4,893,325 samples. Two further lossless images match libjpeg-turbo on the Annex H category-16 rule. The Linux replay at `ad82cd60` exercised 142 stock cases, the two category-16 exceptions, and 53 malformed inputs. Consult the original guide for the compiler pins, medical and photographic fixtures, earlier IDCT disagreements and the full replay command. [macOS receipt](results.json) · [Linux replay](linux/ad82.json) · [Qualification history at 6110b259](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/mjpeg/README.md#qualification)

Two cases depend on the interpretation of the reference.

- **Subsampled fourth plane.** For twelve-bit input, stock interpolates horizontally in words and vertically over the first `width` bytes of each `2 * width` byte row. The standalone decoder initializes the plane and reproduces the fresh-image result, including block-edge padding. In a running stock decoder, untouched bytes can come from a previous picture. In one mixed sequence 90 of 342 frames differed from fresh decodes, all in the untouched span. [Independent projection](high_alpha_check.py) · [Sequence control](high_alpha_stream.py) · [Frame observations](high-alpha-streams.json)
- **Lossless difference category 16.** T.81 Annex H assigns the value 32768 to category 16 with zero following magnitude bits. For the one-pixel fixture, Vive and libjpeg-turbo return `0x0000` and pinned FFmpeg returns `0x6000`. For the two-fragment DICOM, Vive matches all 262,144 libjpeg-turbo samples, and stock reports entropy exhaustion and emits a damaged frame with exit zero. [Independent oracle](lossless_check.py) · [Normative rule](https://www.w3.org/Graphics/JPEG/itu-t81.pdf) · [DICOM source](https://github.com/pydicom/pydicom-data/tree/abc42b90985fb6cf385aa4af766d2c9c94a257a4/data_store/data)
