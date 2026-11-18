# IVF packet and file handling

All seven registered IVF callbacks run in Surface. The demuxer consumes the wire header, allocates and describes the video stream, validates the clock and publishes the native packet status, timestamp and position. The muxer selects the VP9 or AV1 bitstream filter, emits the header and packets in AVIO order, and rewrites the frame count on seekable outputs. FFmpeg supplies AVIO calls, stream allocation, codec lookup, packet acquisition and bitstream-filter execution. [Callbacks](ivf_callbacks.vive) · [Wire format](ivf.vive) · [FFmpeg registration](ivf.patch)

Stock and checked FFmpeg 8.1.1 produced identical complete IVF files and pipe output for VP8, VP9 and AV1 on Linux. The seekable outputs recorded seven packets each. Pipes preserved the unknown count, `0xffffffff`. FFmpeg applied the VP9 superframe filter and inserted AV1 temporal delimiters through the AV1 metadata filter. An independent FFmpeg with software decoders matched all 21 decoded frames from the originals and remuxed outputs. Twelve additional commands compared unknown codec tags, truncated headers and payloads, signed packet sizes and timestamps above 32 bits. [Registered observations](results/ivf-registered-linux.json)

The public AVIO test also compared 42 reads and 84 writes under ASan/UBSan. It used 1-, 7- and 32-byte buffers, direct and buffered access, three-byte read fragments, seekable and pipe outputs, and I/O failures during header, packet and trailer transfer. It kept the first packet alive after the input context closed. Return codes, retained packets, final positions, sink bytes and I/O call counts matched stock in all 126 cases. Four independently altered checked operations changed the real programs' detection, packet PTS, file count and VP9 filter selection. [Public API traces](results/ivf-public-avio.txt)

The standalone `vive-vp8` reports packet, keyframe and visible-picture counts for VP8-in-IVF, including streams with interframes. It decodes keyframes, hidden pictures and interframes through the [checked VP8 session](decoder/README.md), withholding output until the complete input succeeds. Seven streams with 55 visible pictures and 90,365 bytes matched pinned FFmpeg in release and sanitizer builds. They include profiles 0–3, a hidden keyframe, unknown packet counts and 64-bit timestamps. Independent libwebp decoded all 32 original keyframes. This test exposed a prior standalone filter regression. In profiles 1 and 3 the first picture had global filter level zero but nonzero mode and reference deltas. The old decoder altered 49 bytes in that picture. FFmpeg and libwebp preserved those pixels, and the corrected raster skips filtering at global level zero. That earlier test used a keyframe-only decoder and recorded transactional refusal of interframes. The current CLI accepts interframes and still preserves existing outputs when decoding fails. [Standalone observations](results/ivf-standalone-linux.json)

Both registered builds passed the 17 original WebM comprehensive IVF tests (`fate-vp8-test-vector-*`), matching FFmpeg's references for 844 visible pictures. A later run with public Core `f4a68166` also passed the nine-picture `fate-vp8-sign-bias` test, bringing the total to 18 upstream targets and 853 visible pictures. The separate `fate-vp9-05-resize` fixture was unavailable in both runs. Automatic format selection, forward and backward packet seeks, and the default VP8 output codec also matched stock FFmpeg. [Original 17-vector results and seek observations](results/ivf-fate-linux.json) · [Official WebM inputs](https://chromium.googlesource.com/webm/vp8-test-vectors/+/8afcf0579a9d5221ff892dd197af21ac3d56962d)

The selected container work has no hardware dependency. Public FFmpeg probing, generic indexing and seeking, AVIO effects, bitstream filters and integrated codec execution still include native FFmpeg code. Other upstream consumers, codecs, external fixtures and platforms require separate grading.

```sh
python3 ports/ffmpeg/vp8/ivf_build.py --out "$BUILD" --archive "$FFMPEG_TAR" --stock
python3 ports/ffmpeg/vp8/ivf_build.py --out "$BUILD" --archive "$FFMPEG_TAR" \
  --native-c "$NATIVE" --runtime "$RUNTIME"
python3 ports/ffmpeg/vp8/ivf_check.py --stock "$BUILD/stock" --checked "$BUILD/vive" \
  --native-c "$NATIVE" --runtime "$RUNTIME" --core-revision "$CORE" \
  --work "$WORK/registered" --encoder "$VPX_AOM_FFMPEG" --results "$WORK/ivf.json"
# Place the original WebM vectors in "$FATE/vp8-test-vectors-r1".
python3 ports/ffmpeg/vp8/ivf_role_check.py --stock "$BUILD/stock" --checked "$BUILD/vive" \
  --fate-suite "$FATE" --work "$WORK/fate" --results "$WORK/ivf-fate.json"
python3 ports/ffmpeg/vp8/ivf_tool_check.py --candidate "$VIVE_VP8" --stock "$BUILD/stock/ffmpeg" \
  --libwebp-oracle "$WEBP_ORACLE" --encoder "$VPX_AOM_FFMPEG" \
  --work "$WORK/standalone" --results "$WORK/ivf-standalone.json"
```

The IVF checker requires the selected `--native-c` and an explicit `--results` destination. If the runtime is outside `core/runtime`, pass `--runtime` from the same compiler installation.
