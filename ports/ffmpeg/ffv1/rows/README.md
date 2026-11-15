# FFV1 row coding and slice framing

Enable the row provider alongside the [Rice residual pair](../README.md) to move FFV1 row coding and slice framing into Vive. The registered FFmpeg 8.1.1 software encoder and decoder run the complete Rice **row** in Vive for symbol widths 1–19. The row computes the median predictor, selects the signed quantization context, emits or reads the adaptive run and its interruption, carries the run index, and updates the residual context. Range-coded rows use the same checked predictor, signed folding and reconstruction. Their arithmetic coder and probability states still belong to FFmpeg. [Checked rows](lines.vive) · [Range-coder boundary](range.vive) · [Pinned native row encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/ffv1enc_template.c) · [Pinned native row decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/ffv1dec_template.c)

Vive counts the version 3/4 slices backwards, locates each payload, emits its 24-bit length when present, and handles the error-status byte and IEEE CRC. It supports the old first slice without a length field and both CRC conventions. It verifies that the first slice consumes the remaining packet prefix. The encoder publishes no packet on checked refusal. The decoder excludes lengths, status and CRC from the Rice input, marks refused slices, wakes dependent frame threads and withholds the failed frame. A CRC mismatch itself follows FFmpeg’s existing damage-concealment policy. [Slice procedures](footer.vive) · [Registration patch](ffv1_rows.patch)

FFmpeg still owns the AVFrame, padded sample rows, quantization/context storage, plane traversal, RGB transforms, remapping, arithmetic-coded headers and allocation. The native adapter lends disjoint spans to the checked row. It exposes the last partial output byte and restores the ordinary FFmpeg bit writer at the exact returned position. Hardware decoding, raw per-bit PCM slices and wider symbolic modes continue through FFmpeg. [Adapter](ffv1_rows_adapter.h) · [Exported ABI](ffv1_rows_vive.h)

## Registered comparison

Stock and checked FFmpeg encoded 70 frames over 15 profiles. All codec packets, extradata, packet clocks, durations and flags matched. Four stock/checked encoder–decoder combinations each reproduced 2,338,602 independently authored bytes. The matrix includes odd chroma dimensions, changing alpha, multiple slices, frame threads and remapped high-depth samples. The 16-bit planar RGB half-float case exercises 17-bit transformed residuals. Seven named upstream FATE cases also passed in each build. [Checker](media_check.py) · [Registered results](results/media.json)

| Registered path | Frames | Packet bytes | Measured calls in each direction |
| --- | ---: | ---: | --- |
| Rice rows | 46 | 439,904 | 10,494 full rows, 815,183 signalled residuals |
| Range-coded rows | 24 | 98,548 | 144,522 pixel predictions, with checked differences on write and reconstruction on read |

The 70 frames used 232 checked slice seals and 232 slice lookups. Of those slices, 202 included CRCs. A diagnostic relink forced row, prediction, range difference, reconstruction, slice count, length, CRC and seal refusals through the registered entry points. Each reached refusal produced no packet or frame. Forcing Rice-only operations on a range-coded file still produced its original output. The release library has no environment fault switch. [Diagnostic shim](dispatch.c)

With two entropy bytes deleted from a middle delta and its length repaired, stock returns the first key, a wrong image and the next key. Both checked variants return the two intact keys. Corrupting the slice length drops the offending frame in all three builds. Changing the CRC or protected status byte under either CRC convention makes all three builds log the mismatch and substitute the previous image. The trials use one and two requested frame threads.

The experimental version 2 clip from the residual checkpoint retains its six byte-identical packets. Stock’s last three decoded frames are wrong and its third image varies between processes. The residual-only decoder stops after emitting three frames. The complete row decoder refuses one frame earlier and emits exactly the two intact initial frames. These three outcomes are separate from the lossless positive profiles. [Damage and v2 records](results/media.json)

## Standalone gray FFV1

The standalone program writes and reads real classic AVI files with a single FFV1 v0 gray8 stream, progressive frames, default context-model-0 quantization and Rice entropy. It accepts variable geometry, rational frame rates, keyframes and intervening deltas. Vive prepares the quantization tables and context banks, walks each frame, performs prediction and coding, and validates the complete packet. A delta requires accepted previous state. The Python host reads or writes the RIFF container and owns buffers. [Checked frame codec](gray.vive) · [AVI program](standalone.py)

This fixed profile has an 18-byte key header and a one-byte delta header. Its version, coder, color model and quantization tables are fixed, so neither header depends on the frame dimensions or pixels. The independent oracle regenerates both using the original FFmpeg range coder and `write_header`. The decoder refuses other configurations, unknown headers, initial deltas, truncated frames and extraneous trailing bits. The tested AVI reader accepts a single RIFF segment and an un-nested video packet list. [Native header oracle](row_ref.c)

Fifteen size/GOP combinations produced 90 codec packets totaling 153,838 bytes. Stock and standalone generated identical packets, timestamps and flags. Stock, registered checked FFmpeg and the FFmpeg-free decoder each decoded both producers, with 279,288 authored gray bytes per combination of producer and decoder across the cohort. The 15 combinations include 1×1, 5×7, 65×37, 128×64 and 257×19 at GOP sizes 1, 3 and 12. Fifteen unsupported or damaged AVI controls emitted no pixels. The standalone shared object linked only the macOS system library. [Standalone and linkage results](results/media.json)

## Direct boundary checks

The native oracle compiles the original `ffv1enc.c` and `ffv1dec.c` and directly calls their private row templates. It compares encoded bits, bit positions, run index, all live context fields and reconstructed sample words. There are 190 input rows and two checked memory representations, little- and big-endian, giving 380 row comparisons and 30,932 samples. Seventy-six of those comparisons require only run coding. The packed-order tests both ran on an arm64 little-endian host. All encoded rows match the native writer, and every checked reader reconstructs its authored samples. [Native oracle](row_ref.c) · [Runner](rows_check.py) · [Direct results](results/rows.json)

One synthetic 19-bit row exposes a difference in the pinned stock reader, in both memory representations. At bit offset seven, a 26-bit code needs the high bit of the fifth byte. Stock’s 32-bit lookahead shifts zero into that position and returns −179401. Vive consumes the physical bit and returns the authored +179396. Clearing that particular bit makes both readers return −179401. Both consume 26 bits in the isolated case. The widest symbol in the registered positive media was 17 bits. [Reduced byte sequence, context and row results](results/rows.json) · [Native Golomb reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/golomb.h)

A separate comparison covers 150 footers across FFV1 versions 0–4, both CRC seeds, physical short sinks and chained reverse parsing. In an independently linked ASan/UBSan executable, 18 exact frame allocations decoded, 2,066 truncated physical packets and 54 undersized work views refused, and 96 exact footer allocations passed. Sanitizers covered the generated codec and fixture. The registered FFmpeg executables were ordinary production builds. [Physical guard](guard.c) · [Sanitizer results](results/rows.json)

## Reproduce

The tested environment was FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, Core nativeC and runtime headers `fc5d5d5307b5efda65744ae73528238c06740a34`, Apple Clang 21.0.0 and arm64 macOS. The implementation uses checked Core exports, including a tabulated scalar CRC byte step. No timings were taken.

```sh
python3 ports/ffmpeg/ffv1/rows/build.py --mode all \
  --archive .research-cache/ffmpeg/n8.1.1.tar.gz \
  --native-c /path/to/fc5d5d53/core/.lake/build/bin/nativeC \
  --runtime /path/to/fc5d5d53/core/runtime
python3 ports/ffmpeg/ffv1/rows/rows_check.py --sanitize --report rows.json
python3 ports/ffmpeg/ffv1/rows/media_check.py --fate --report media.json \
  --residual-baseline .research-cache/ffmpeg/ffv1-rice/vive
```

Build the optional earlier comparator with the [residual recipe](../README.md), or omit `--residual-baseline`. For only the standalone codec, use `--mode standalone`, which does not use the FFmpeg archive. The example reads tightly packed frames from standard input and writes AVI to standard output.

```sh
python3 ports/ffmpeg/ffv1/rows/standalone.py \
  --library .research-cache/ffmpeg/ffv1-rows-builtin/link/ffv1gray.so \
  encode --width 65 --height 37 --rate 30000/1001 --gop 3 < input.gray > output.avi
python3 ports/ffmpeg/ffv1/rows/standalone.py \
  --library .research-cache/ffmpeg/ffv1-rows-builtin/link/ffv1gray.so \
  decode < output.avi > decoded.gray
```

For the combined FFmpeg build, apply the residual patch first and then the row patch. Enable both `--enable-libvive-ffv1-rice` and `--enable-libvive-ffv1-rows` in version 3 license mode. Expose the two adapter include directories and link `libvive_ffv1_rice.a` and `libvive_ffv1_rows.a`. The patch includes LGPL-licensed FFmpeg context. [Build helper](build.py) · [FFmpeg license texts](../../upstream/licenses)
