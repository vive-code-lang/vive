# FFV1 version 3 planar video

Use this standalone codec to encode or decode complete FFV1 version 3 packets without linking libavcodec. The AVI command uses the existing Vive AVI reader and writer through two packet callbacks. It can emit a picture or packet while its producer still holds standard input open. The packet codec also accepts container-supplied dimensions, codec configuration and packet bytes directly. [Checked packet and frame code](packet.vive) · [Planar sample coding](plane.vive) · [Packet interface](codec.py) · [AVI command](file.py)

Vive codes the global configuration, quantization runs, optional initial probabilities, slice headers, Rice runs and range-coded residuals. Each keyframe resets its slice's luma, shared chroma and optional alpha context banks. Deltas keep those banks. Prediction rows start fresh on each plane and retain the two preceding lines for the five-input context model. The decoder checks slice extent, coverage and CRC before returning the picture. An invalid picture invalidates dependent entropy state. A subsequent keyframe can start a fresh group. [Configuration](config.vive) · [Range coder](rac.vive) · [Golomb–Rice rows](../rows/lines.vive)

The packet interface handles planar YUV and YUVA, the standard version 3 slice checksum or no checksum, and explicit slice grids. It carries field order and sample aspect ratio. The encoder follows FFmpeg 8.1.1's switch from requested Rice to custom range coding above eight bits. The file command reads and writes a single FFV1 AVI video stream. FFmpeg's RGB component transform, gray/YA coding, version 4 remapping, native error concealment and rate-control training are outside this implementation. The decoder accepts a trained version 3 configuration. A delta that changes an existing plane's quantization-table index requires another keyframe in this profile.

## Linux comparison

FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` encoded independently authored frames. Vive generated its own single-pass configuration records and encoded those same frames. The comparison used the complete configuration and packet bytes, decoded planes, and ffprobe's packet times, sizes and key flags. Both encoders' AVIs decoded back to the authored bytes with stock FFmpeg. [Case records](linux.json) · [Comparison program](check.py)

| Workload | Result |
| --- | --- |
| Single pass | 43 profiles, 258 pictures, 984 slices and 717,414 coded packet bytes. All matched. The inputs span 21 pixel formats, six chroma layouts, 8–16-bit samples, alpha, two context models, and 1, 4 or 6 slices. |
| Trained range coder | Stock's two passes produced a 17,258-byte configuration for 10-bit YUVA 4:2:2. It changed 474 transition entries and used 144,713 non-neutral initial probabilities. Vive re-encoded that configuration and all 24 packets exactly and recovered 884,736 source bytes. |
| Picture metadata | Top-field-first, bottom-field-first and progressive 4:2:2 pictures carried a 4:3 sample aspect ratio. The encodings matched stock for all 18 pictures. These pictures are included in the single-pass row. |
| Pipes | The decoder emitted the first 1,267-byte picture before receiving the remainder of the AVI. The encoder emitted the 1,682-byte first packet before receiving the second raw picture. Both commands completed after the producers sent the remaining input. Stock decoded all 7,602 bytes of the pipe-produced AVI. |
| Damage and recovery | Ten refused inputs cover configuration CRC, missing keyframe, malformed footer, damaged slice, invalid repeated or missing rectangles, and shortened entropy data with a regenerated valid CRC. The file decoder preserved its first complete picture. A subsequent valid keyframe reset the packet decoder after the damaged delta. |
| Selected-code control | Adding one to every decoded range residual in the Vive source made the real compressed keyframe fail the range termination check. The normal build reproduced all its pixels. |

The damaged six-picture AVI exposed a deliberate difference in failure behavior. On this input, even with `-xerror -err_detect explode`, stock FFmpeg logged a CRC mismatch, returned zero and wrote 7,602 bytes. Vive returned status 1 after writing the undamaged 1,267-byte prefix.

The normal and ASan/UBSan runs produced the same case records on Linux x86-64. Both used the compiler and runtime from Core `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`, built with Lean 4.19.0. The sixteen imported source and build files outside this directory came from Vive `127e50ccb34c74efd6cb1a29c4f5945ac1faf27b`. Clang 18.1.3 built the normal shared library. GCC 13.3 built the instrumented library with nonrecovering address and undefined-behavior checks. The Python-host run disabled leak detection. The independent stock executables kept their original build flags.

## Reproduction

Point `STOCK` to the FFmpeg 8.1.1 executable with its matching sibling ffprobe. The stock build needs FFV1, rawvideo, AVI, the `setfield` and `setsar` filters, and two-pass encoding support.

```sh
D=ports/ffmpeg/ffv1/v3
python3 "$D/build.py" --native-c "$NATIVE" --runtime "$RUNTIME" --out "$WORK/normal"
python3 "$D/build.py" --native-c "$NATIVE" --runtime "$RUNTIME" --out "$WORK/mutant" --mutate-range
python3 "$D/check.py" --stock "$STOCK" --library "$WORK/normal/ffv1v3.so" \
    --mutant "$WORK/mutant/ffv1v3.so" --report "$WORK/linux.json"
python3 "$D/file.py" --library "$WORK/normal/ffv1v3.so" encode \
    --width 640 --height 360 --subsampling 420 --grid 2 2 --gop 12 < frames.yuv > video.avi
python3 "$D/file.py" --library "$WORK/normal/ffv1v3.so" decode < video.avi > decoded.yuv
```

The FFV1 bitstream procedures follow FFmpeg's LGPL-2.1-or-later codec and range coder. The Python host and AVI bridge use the project license. [FFmpeg license](../../upstream/licenses/COPYING.LGPLv2.1)
