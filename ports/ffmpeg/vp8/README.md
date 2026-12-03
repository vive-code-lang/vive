# VP8 in Vive

The standalone decoder accepts a raw VP8 keyframe, a still lossy WebP image or VP8 video in IVF. Vive reads frame headers, arithmetic-coded partitions, reference updates, macroblock modes and residual coefficients. It computes the predictions, inverse transforms, deblocking and final crop. For WebP it also restores raw or VP8L-compressed alpha. The host owns the input and output buffers and publishes the image only after decoding succeeds. The Linux executable links only libc. [Buffer layout and sources](format.md) · [IVF container and whole streams](ivf.md)

## Decode a VP8 picture

Build `nativeC` with the pinned Core toolchain, then run from the repository root. Given a still lossy WebP file, inspect its geometry and decode its visible planes. Use `raw` for a VP8 keyframe or `ivf` for a video stream. The standalone builder accepts `--native-c` and `--runtime` to select a compiler/runtime pair and `--sanitize` to instrument the executable. [Core setup](../../../core/README.md#try-it) · [Output layout](format.md)

```sh
(cd core && lake build nativeC)
work=$(mktemp -d)
python3 ports/ffmpeg/vp8/build.py --out "$work"
"$work/vive-vp8" info webp image.webp -
"$work/vive-vp8" decode webp image.webp "$work/planes.bin"
```

## Choose a registered decoder

The registered `vp8` reads its frame headers and partitions, macroblock modes, motion and residual tokens, threading plans and pixel operations through checked Surface. The separate `vp8_vive` registration runs the full keyframe and inter-frame raster on the same packets. [Video decoder and conformance tests](decoder/README.md)

In registered FFmpeg, the opt-in `--enable-libvive-vp8-dsp` installs Vive motion prediction and loop filtering for Y, U and V. The reference and destination can have different or negative strides. VP8 profile 0 uses four- or six-tap interpolation at fractional positions. Profiles 1–3 use bilinear prediction. Both passes clip in the specified order. Little-endian builds also install the full and DC-only inverse DCT and inverse Walsh transform, consuming the same coefficient slots as stock. This DSP option composes with the checked decoder packages. VP7 keeps its original dispatch. [Registered integration](register.patch)

## Recorded keyframe and DSP comparisons

On Linux, 40 generated keyframes matched FFmpeg 8.1.1 and libwebp 1.6.0 on all 70,592 visible YUV(A) bytes. FFmpeg read the WebP from both a file and a pipe. Vive also decoded each raw VP8 packet without the container. The corpus varies quality, partition count, segment count, simple and normal filters, alpha and geometry from 1×1 through 79×65. Seven invalid packets preserved the existing output and emitted no partial pixels. Both ordinary and ASan/UBSan builds passed. These runs used the generated corpus. The two external FATE input files were unavailable on this host. [Ordinary cases](results/keyframes-linux.json) · [Sanitizer cases](results/keyframes-linux-sanitized.json)

Two independently configured FFmpeg 8.1.1 builds decoded eight IVF streams at 80×64 and 67×49, across all four VP8 profiles. The 24 keyframes and 168 interframes matched on all 1,215,648 bytes and on packet and frame metadata. The direct sanitizer comparison with FFmpeg's C callbacks covered 4,608 motion blocks, 1,440 filter edges and 4,096 transform and coefficient-custody pairs. Changing the Vive motion source first changed frame 1. Separate changes to the edge, residual and Walsh operations each changed frame 0. These historical results cover the DSP options. The complete software raster has its own conformance check. [Registered Linux results](results/dsp-linux.json)

The standalone decoder's Walsh transform scatters sixteen DC terms into the luma blocks. Core `adfb9336` lets it pass `coeff[0,512]` and `coeff[768,32]` to the same checked operation used by the registered decoder. The compiler verifies the constant windows are disjoint. The release and sanitizer builds each retained all 40 pictures, 70,592 bytes and seven refusals from the original `732ff305` decoder built with Core `e7c2ebc4`. [Compiler and consumer replay](results/disjoint-walsh-linux.json)

To reproduce the historical keyframe and DSP measurements above, use the Core compiler and runtime from `adfb9336060432dc49876fc10644f0f6353885e6`, the pinned FFmpeg 8.1.1 archive and a separate FFmpeg with libvpx for generating the IVF inputs. The libwebp fixture generator expects a static libwebp install at `$REF/webp-install` and a pinned FFmpeg with the WebP decoder, WebP demuxer and rawvideo output at `$REF/stock-enc/ffmpeg`. The standalone check accepts the original FATE files through `--fate-dir DIR`.

```sh
python3 ports/ffmpeg/vp8/key_check.py --reference "$REF" --out "$WORK/key" --generated-only \
  --native-c "$NATIVE" --runtime "$RUNTIME" --core-revision "$CORE" --results "$WORK/key.json"
python3 ports/ffmpeg/vp8/native_build.py --archive "$FFMPEG_TAR" --out "$WORK/video" --stock
python3 ports/ffmpeg/vp8/native_build.py --archive "$FFMPEG_TAR" --out "$WORK/video" \
  --native-c "$NATIVE" --runtime "$RUNTIME"
python3 ports/ffmpeg/vp8/registered_check.py --stock "$WORK/video/stock" --checked "$WORK/video/vive" \
  --native-c "$NATIVE" --runtime "$RUNTIME" --core-revision "$CORE" --encoder "$VPX_FFMPEG" \
  --work "$WORK/check" --results "$WORK/dsp.json"
```
