# HEVC supplementary enhancement information

FFmpeg's HEVC decoder and parser call the same SEI reader. The Surface implementation reads each extended message type and size, separates prefix and suffix payloads, and updates the retained picture hash, picture timing, recovery point, active SPS, timecodes and 3D reference-display information. It preserves partial field writes on a malformed message. That matters when FFmpeg reuses the SEI record for the next picture. [Message framing](framing.vive) · [Payload decoding](messages.vive)

The adapter exposes FFmpeg's bit reader, native struct fields, logging and common H.264/HEVC SEI service. The parent NAL bit reader keeps its cursor, and each payload gets its own bit and byte readers. Prefix type 256 is the historical HM spelling for a picture hash. FFmpeg's normal suffix hash type is 132. [FFmpeg adapter](hevc_sei_adapter.h)

Build from the repository root with the pinned FFmpeg 8.1.1 archive and two HEVC elementary streams from the upstream FATE corpus.

```sh
python3 ports/ffmpeg/h26x/hevc_sei/build.py stock --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/h26x/hevc_sei/build.py vive --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/h26x/hevc_sei/check.py "$BUILD/stock" "$BUILD/vive" \
    "$FATE/hevc-conformance/CONFWIN_A_Sony_1.bit" \
    "$FATE/hevc-conformance/WP_A_MAIN10_Toshiba_3.bit"
```

On Apple arm64, the registered decoder matched stock on 622 direct calls, including 66 invalid-data returns. The test compares the return code, cursor and retained metadata after each call. The original and augmented conformance streams matched all 632 frame CRCs and the full frame records reported by ffprobe. Four upstream FATE references passed for AFD/timecode, HDR10+, HDR Vivid and multiview position. [Probe and stream comparison](check.py)
