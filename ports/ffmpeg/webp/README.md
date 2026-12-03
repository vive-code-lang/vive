# Standalone lossless WebP

`vive-webp encode WIDTH HEIGHT INPUT OUTPUT` writes a complete VP8L image from tightly packed RGBA8 pixels. A final `RGBA_PALETTE` argument changes the input to one byte per pixel and supplies 1–256 RGBA entries. Use `-` for standard input or output. Dimensions range from 1 through 16,384 on either axis. Alpha is unassociated, and zero-alpha pixels retain their RGB bytes. [Public ABI](webp.h)

The checked encoder writes the VP8L header, images and prefix trees, including the length-code alphabet and the RIFF length and padding. Constant channels contribute a single-symbol tree and need no bits per pixel. Varying channels use canonical eight-bit literal codes. Indexed input writes a genuine color-indexing transform. It delta-codes each palette component, then packs one, two, four or eight pixels into each green byte, starting a new bundle on every row. The C command reads and writes files and pipes and supplies the output allocation. Its release executable on macOS links only `libSystem`. [Encoder](encode.vive) · [Bit writer](bits.vive) · [VP8L format](https://www.rfc-editor.org/rfc/rfc9649.html#section-3)

`vive-webp info INPUT` checks the RIFF length, WebP form, chunk bounds and zero padding, VP8L signature/version and dimensions. It reports the VP8L byte span and its encoded alpha hint. For extended stills it also checks the `VP8X` canvas, feature flags, metadata multiplicity, ICC ordering and the single image. Unrecognized chunks are ignored. A simple file with an unknown chunk before `VP8L` is admitted and decoded by pinned FFmpeg, while libwebp 1.6.0 refuses it. The structural inspector can accept a correctly framed but truncated entropy stream. [RIFF reader](riff.vive) · [WebP container](https://www.rfc-editor.org/rfc/rfc9649.html#section-2)

The encoder does not choose its own palette or emit predictor/color/subtract-green transforms, LZ77 backward references, color caches or meta-prefix images. The encoder has no lossy VP8 mode, animation or metadata writer. Compressed output depends on its own tree and transform choices. FFmpeg and libwebp serve as test oracles.

## Decode

`vive-webp decode INPUT OUTPUT` reconstructs one static VP8L image as tightly packed RGBA8 bytes. `decode-argb` produces the pinned FFmpeg decoder's native ARGB order. Both commands accept files and pipes. The corresponding C functions publish pixel bytes and the written count only after the complete image decodes. The existing RIFF inspector supplies dimensions and distinguishes static VP8L from VP8 and animation. [Header](webp.h) · [Allocation and callback host](decode.c)

Checked Vive reads simple and canonical prefix trees, length-code repeats, spatial prefix groups, literal pixels, LZ77 lengths, all 120 neighboring distance offsets and linear distances, and color caches with 1–11 index bits. It reconstructs predictor tiles with all 14 modes, signed color transforms, subtract-green, and delta-coded palettes with row-local index packing. Transforms are applied in reverse stream order. The host owns the work buffers, including decoded transform and prefix-group images. [Entropy](entropy.vive) · [Huffman trees](huffman.vive) · [Transforms](transforms.vive) · [Predictors](predict.vive)

One valid two-symbol stream transmits green symbols 140 and 7 in descending order. FFmpeg 8.1.1 assigns bit 0 to 140 and bit 1 to 7. libwebp 1.6.0 builds canonical codes in symbol order and returns the opposite greens. The checked decoder selects FFmpeg's ordering. [Pinned decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/webp.c) · [Simple prefix codes](https://www.rfc-editor.org/rfc/rfc9649.html#section-3.7.2.1.1)

Release and ASan/UBSan independently decoded four original FATE inputs, 73 direct RGBA/indexed encodes, 96 libwebp-generated streams, and 36 forced-feature fixtures. Every FFmpeg comparison matched, totaling 10,783,116 RGBA bytes. The four native ARGB FATE outputs also matched. Twenty malformed entropy streams left the caller's destination, written count and existing output file untouched. [Fixture producer](decode_check.py) · [Controlled VP8L streams](decode_fixtures.py) · [Retained decode result](decode-results-macos.json)

The native FFmpeg `webp` decoder also uses the checked VP8L and VP8 readers for registered AVCodec callbacks, including alpha and frame metadata. [Registered integration and replay](registered/README.md)

## FFmpeg still-image entry

`vive-webp encode-ffmpeg WIDTH HEIGHT RAW_FORMAT INPUT OUTPUT` exercises the single-frame encoder adapter. It accepts RGBA, BGRA, ARGB, ABGR, RGB24, BGR24, gray and pal8 frames. The adapter accepts dimensions up to 16,383, matching the public libwebp encoder limit. Its checked conversion emits zero RGB for pixels with zero alpha. The direct RGBA/indexed encoder still preserves the caller's hidden RGB. [Public adapter](output.h) · [Packed sample conversion](output.vive)

With both libwebp encoders enabled, FFmpeg 8.1.1 selects `libwebp` for `-c:v libwebp` and `libwebp_anim` for `-c:v webp` or an implicit WebP output codec. Each defaults to lossy VP8. A single frame with `-lossless 1` uses VP8L. The independent adapter handles this explicit lossless still-image case. It does not implement animation, lossy encoding, or libwebp's preset, quality and compression-level choices. [Pinned options and defaults](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/libwebpenc_common.c) · [Option producer](option_check.py)

All eight tested raw layouts produced exactly the stock RGBA pixels on an opaque, semitransparent and transparent color fixture. On a 71×37 gradient, every visible pixel matched exactly. FFmpeg/libwebp chose nonblack hidden RGB for 237 of 238 fully transparent pixels under both the explicit still encoder and descriptor alias. The independent encoder produced transparent black at all 238. [Retained option comparison](options-results-macos.json) · [libwebp residual policy](https://github.com/webmproject/libwebp/blob/4fa21912338357f89e4fd51cf2368325b59e9bd9/src/enc/predictor_enc.c)

## Registered command

The ordinary `vive-ffmpeg` build recognizes VP8L in named WebP files, automatic input pipes, the `webp_pipe` demuxer and the existing `image2` and `image2pipe` paths. A series of complete RIFF stills can be decoded in order. The raw sink defaults to ARGB and supports tested RGBA, BGRA, ABGR, RGB24, BGR24 and gray conversions. It can use the existing checked image geometry code. Six frame limits and nine nearest, bilinear and bicubic resizes matched stock. Selected frames are validated before the destination opens. [Image stream](stream.c) · [Packed output](render.vive) · [CLI evidence](cli-results-macos.json)

For encoding, select `-lossless 1` and supply the packed raw input layout. The driver supports a single selected frame through `-c:v libwebp`, `-c:v webp`, `-c:v libwebp_anim`, or WebP format/extension selection. A limit of one accepts the first frame of a longer raw stream. A limit of zero writes no bytes. The command refuses lossy output and multiple selected frames, including the WebP animation that stock can write from multiple inputs. It does not silently substitute a still for an animation. Encoded WebP bytes may differ from stock. The qualified raw sample, hidden-alpha and compression boundaries above also apply here. [Registered CLI producer](cli_check.py)

```sh
vive-ffmpeg -i input.webp -f rawvideo -pix_fmt rgba output.rgba
vive-ffmpeg -f rawvideo -pixel_format rgba -video_size 64x48 -i frame.rgba \
  -c:v libwebp -lossless 1 -f webp output.webp
```

## Reproduce

The pixel comparisons use Pillow with WebP support as an independent decoder. Install Pillow in the Python environment used for the checkers, then confirm that `python3 -c "from PIL import features; print(features.check('webp'))"` prints `True`.

Use the ordinary Core compiler built from `fc5d5d5307b5efda65744ae73528238c06740a34`. The reference builder takes the FFmpeg codeload archive for release 8.1.1, commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, at `.research-cache/ffmpeg/n8.1.1.tar.gz` by default. It retains upstream sources and their license files in the ignored build directory, downloads four public FATE assets and runs all five upstream lossless WebP targets. No upstream codec source or FATE image is redistributed in this module. [Reference builder](prepare.py) · [Pinned FATE cases](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/image.mak) · [FATE inputs](https://fate-suite.ffmpeg.org/webp/)

```sh
case_dir=$(mktemp -d)
native=$PWD/core/.lake/build/bin/nativeC
python3 ports/ffmpeg/webp/prepare.py --out "$case_dir/reference"
python3 ports/ffmpeg/webp/build.py --native-c "$native" --out "$case_dir/standalone"
printf '\377\000\143\000' | "$case_dir/standalone/vive-webp" encode 1 1 - "$case_dir/hidden.webp"
"$case_dir/standalone/vive-webp" info "$case_dir/hidden.webp"
"$case_dir/standalone/vive-webp" decode "$case_dir/hidden.webp" "$case_dir/hidden.rgba"
python3 ports/ffmpeg/webp/check.py --native-c "$native" --reference "$case_dir/reference" \
  --out "$case_dir/release" --results "$case_dir/release.json"
python3 ports/ffmpeg/webp/decode_check.py --native-c "$native" --reference "$case_dir/reference" \
  --out "$case_dir/decoder" --results "$case_dir/decoder.json"
python3 ports/ffmpeg/webp/prepare_encoder.py --reference "$case_dir/reference"
python3 ports/ffmpeg/webp/option_check.py --cli "$case_dir/standalone/vive-webp" \
  --reference "$case_dir/reference" --results "$case_dir/options.json"
python3 ports/ffmpeg/build.py --native-c "$native" --out "$case_dir/application"
python3 ports/ffmpeg/webp/cli_check.py --app "$case_dir/application/vive-ffmpeg" \
  --reference "$case_dir/reference" --results "$case_dir/application.json"
```

Repeat with `--sanitize` and a separate output directory to instrument the standalone command and ABI tests. It checks exact pixel values from named files and pipes, every packing threshold, transparent RGB, maximum dimensions on a single axis, FATE source re-encoding, malformed RIFF topology, invalid index/table/raw lengths, preserved output sentinels and source/output aliases. [Producer](check.py) · [Retained result](results-macos.json)

The baseline checker takes `--reference` and `--out` as required paths; `--results` selects the receipt location. Keep its generated fixtures and build outputs in scratch, and use the separate decode and CLI checks for those public paths.
