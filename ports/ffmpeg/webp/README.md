# Standalone lossless WebP

`vive-webp encode WIDTH HEIGHT INPUT OUTPUT` writes a complete VP8L image from tightly packed RGBA8 pixels. A final `RGBA_PALETTE` argument changes the input to one byte per pixel and supplies 1–256 RGBA entries. Use `-` for standard input or output. Dimensions range from 1 through 16,384 on either axis. Alpha is unassociated, and zero-alpha pixels retain their RGB bytes. [Public ABI](webp.h)

The checked encoder writes the VP8L header, images and prefix trees, including the length-code alphabet and the RIFF length and padding. Constant channels contribute a single-symbol tree and need no bits per pixel. Varying channels use canonical eight-bit literal codes. Indexed input writes a genuine color-indexing transform. It delta-codes each palette component, then packs one, two, four or eight pixels into each green byte, starting a new bundle on every row. The C command reads and writes files and pipes and supplies the output allocation. Its release executable on macOS links only `libSystem`. [Encoder](encode.vive) · [Bit writer](bits.vive) · [VP8L format](https://www.rfc-editor.org/rfc/rfc9649.html#section-3)

`vive-webp info INPUT` checks the RIFF length, WebP form, chunk bounds and zero padding, VP8L signature/version and dimensions. It reports the VP8L byte span and its encoded alpha hint. For extended stills it also checks the `VP8X` canvas, feature flags, metadata multiplicity, ICC ordering and the single image. Unrecognized chunks are ignored. A simple file with an unknown chunk before `VP8L` is admitted and decoded by pinned FFmpeg, while libwebp 1.6.0 refuses it. The structural inspector can accept a correctly framed but truncated entropy stream. [RIFF reader](riff.vive) · [WebP container](https://www.rfc-editor.org/rfc/rfc9649.html#section-2)

The encoder does not choose its own palette or emit predictor/color/subtract-green transforms, LZ77 backward references, color caches or meta-prefix images. Lossy VP8 images, animation, a native VP8L entropy decoder, metadata writing, libwebp compression-level parity and the central FFmpeg dispatcher are outside this checkpoint. The two oracle decoders run as external tests. No FFmpeg or libwebp codec participates in the standalone encoder.

## Reproduce

Use the ordinary Core compiler built from `fc5d5d5307b5efda65744ae73528238c06740a34`. The reference builder takes the FFmpeg codeload archive for release 8.1.1, commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, at `.research-cache/ffmpeg/n8.1.1.tar.gz` by default. It retains upstream sources and their license files in the ignored build directory, downloads four public FATE assets and runs all five upstream lossless WebP targets. No upstream codec source or FATE image is redistributed in this module. [Reference builder](prepare.py) · [Pinned FATE cases](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/tests/fate/image.mak) · [FATE inputs](https://fate-suite.ffmpeg.org/webp/)

```sh
case_dir=$PWD/.research-cache/ffmpeg/webp-lossless
native=$PWD/core/.lake/build/bin/nativeC
python3 ports/ffmpeg/webp/prepare.py --out "$case_dir/reference"
python3 ports/ffmpeg/webp/build.py --native-c "$native" --out "$case_dir/standalone"
printf '\377\000\143\000' | "$case_dir/standalone/vive-webp" encode 1 1 - hidden.webp
"$case_dir/standalone/vive-webp" info hidden.webp
python3 ports/ffmpeg/webp/check.py --native-c "$native" --reference "$case_dir/reference" \
  --out "$case_dir/release" --results "$case_dir/release.json"
```

The producer uses Pillow with WebP support for an independent libwebp decoder. Repeat with `--sanitize` and a separate output directory to instrument the standalone command and ABI tests. It checks exact pixel values from named files and pipes, every packing threshold, transparent RGB, maximum dimensions on a single axis, FATE source re-encoding, malformed RIFF topology, invalid index/table/raw lengths, preserved output sentinels and source/output aliases. [Producer](check.py) · [Retained result](results-macos.json)
