# H.264 quarter-pixel motion compensation

FFmpeg's shared `ff_h264qpel_init` installs the Surface predictor for all 16 fractional positions, both output modes and 4×4, 8×8 and 16×16 blocks. H.264 uses it for luma and full-resolution 4:4:4 chroma at 8, 9, 10, 12 or 14 bits. The same table supplies RealVideo 3/4 and Snow. Snow's separate 2×2 put table uses the same two-sample filter with byte loads and stores. Pixel loads, stores and packed averages use the target's native sample order. Subsampled H.264 chroma uses the [eighth-pixel predictor](../h264_mc_chroma/README.md).

Vive computes the horizontal and vertical six-tap filters, quarter-position mixtures, clipping and destination rounding. The separable diagonal preserves the intermediate precision of the registered filter. FFmpeg’s portable template filters horizontally first, and its x86 packed 10-bit implementation filters vertically first. FFmpeg provides the storage, signed stride and valid source extent. Two stack spans hold at most 512 prediction bytes and 1,344 intermediate bytes per callback. The predictor completes its source borrow before the writer touches the destination. This works for distinct references and for two fields in the same picture. [Vive implementation](qpel.vive) · [H.264 registration](register.patch) · [Adapter](h264_mc_luma_adapter.h) · [Upstream interpolation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264qpel_template.c)

At 10 bits, CPU dispatch determines how the six-tap sum narrows and rounds. The C, AArch64 NEON and x86 packed arithmetic agree for ordinary pixels. They can yield different results during error concealment, when FFmpeg writes two byte-wide DC values into a 16-bit sample. The adapter installs the corresponding Surface arithmetic for exactly the widths and phases selected by FFmpeg. All other depths use the shared scalar arithmetic or the byte-filter fast path.

On Linux x86-64, the stock, checked and separately instrumented FFmpeg decoders produced identical 27,070,464 raw bytes across 530 frames in 28 streams. Instrumentation observed 87,591 completed predictions and writes, including 80,039 luma calls and 3,776 on each of Cb and Cr. The six generated bidirectional streams each reached every width, phase and operation at their selected depth. The decoder used edge emulation 19,336 times, long-term references 5,040 times and current-picture field references 48 times. A separate calculation from the original PCM anchors checked 5,760 predicted luma samples at first-subpartition corners and centers. ASan/UBSan covered 3,840 portable callback comparisons in both stride directions and four short-view refusals. Changing only the checked diagonal shift from 10 to 9 changed 24,558 output bytes across the eight predicted pictures while preserving all sixteen PCM anchors. The records include stream-discovery calls. [Per-stream results](x86_64.json) · [Independent PCM-anchor oracle](oracle.py)

An M5 run passed 185 H.264 conformance, two RealVideo and nine Snow FATE tests. The registered tables matched 6,144 FFmpeg callback comparisons and all 64 direct cases for Snow's 2×2 row on both M5 and big-endian PowerPC64 Linux under QEMU 8.2.2. On PowerPC64, 44 H.264 file and pipe decodes matched 236 stock frame records; RealVideo 3/4 decoding and Snow encoding also matched their stock frame and packet CRCs. [Callback comparison](guard.c) · [Public decoder and encoder checks](check.py)

The initial scalar Linux replay rebuilt both exports from luma source `870fa66cc2fb922484a8ac1d63790aab59857583` using Core `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7` and its runtime. Lean 4.19.0 built the named compiler. Clang 18.1.3 compiled the release and GCC 13.3.0 instrumented the direct comparison. Both generated C files matched the initial emission byte-for-byte. Relinking the decoder and rerunning the full comparison reproduced the complete [Linux result](x86_64.json).

The selected packed-row implementation reproduced that complete record. Full-decoder measurements compare stock FFmpeg, the scalar port and the packed port on six streams. [Performance, harness and raw data](performance.md)

The four-sample 8-bit filters subsequently reduced full-decoder CPU time on three upstream streams. Stock FFmpeg remained faster, and the 10-bit vertical callbacks regressed. [Fractional filtering and conformance results](fractional.md)

Set `STOCK` to a pinned FFmpeg 8.1.1 build and `WORK` to a scratch directory. The default check compares the installed tables against stock, runs eleven H.264 streams covering fractional phases and complementary fields, and changes the diagonal shift to confirm that the decoder exercises it. `--shared-samples` takes a FATE sample directory, decodes RealVideo 3/4 and encodes and decodes a moving 4:1:0 Snow sequence. It compares frame and packet CRCs and records checked callback counts, widths and phases for each codec. Four motion vectors per macroblock exercise Snow’s smallest chroma blocks. `--extended` adds the retained [20-stream reconstruction corpus](../upstream/h264_pred.md).

```sh
PORT=ports/ffmpeg/h264_mc_luma
python3 "$PORT/native_build.py" --out "$WORK" --archive "$FFMPEG_ARCHIVE" \
  --core "$CORE" --cc clang
python3 "$PORT/check.py" --stock "$STOCK" --vive "$WORK/vive" --extended "$EXTENDED" \
  --native-c "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" \
  --cc clang --shared-samples "$FATE_SAMPLES" --report "$WORK/qualification.json"
```

The checked interpolation adapts FFmpeg's LGPL-2.1-or-later H.264 quarter-pixel code, copyright Michael Niedermayer. The configure option requires `--enable-version3`. [Upstream licenses](../upstream/licenses)
