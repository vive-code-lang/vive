# HEVC VPS writer

FFmpeg's Intel Quick Sync encoder can receive an SPS and PPS without a video parameter set. Its CPU helper parses the SPS, builds the matching VPS, escapes it and prepends it to the encoder extradata. The checked writer serializes the VPS fields and sublayer profiles into an RBSP. [Surface writer](encode.vive) · [FFmpeg adapter](vps_writer_adapter.h)

From the repository root, build the stock and checked variants against the pinned FFmpeg archive. Pass raw HEVC streams for decoded-frame comparisons.

```sh
python3 ports/ffmpeg/h26x/hevc_vps_writer/build.py stock --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/h26x/hevc_vps_writer/build.py vive --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/h26x/hevc_vps_writer/check.py "$OUT/stock" "$OUT/vive" \
    clip.hevc --fate-samples "$FATE_SAMPLES"
```

The direct probe compares output lengths, all buffer bytes and diagnostics. It covers profile and level flags, field order, 32-bit timing values, unsupported layer sets and HRD, and buffers that end on either side of a reservoir flush. FFmpeg can write complete words before reporting an unsupported feature. A full reservoir can also be discarded with a diagnostic while the shorter final flush succeeds. A separate child process checks the assertion when the final bytes cannot fit. [Direct cases](check.py)

The same probe runs FFmpeg's `generate_fake_vps` on SPS and SPS/PPS data from the supplied streams and FATE samples. In a QSV-enabled build it compiles the QSV encoder translation unit. On other platforms it compiles the exact helper body from the pinned source. Both call the real FFmpeg SPS reader and byte-stream functions. The test replaces the original VPS in each supplied stream and decodes it again to compare the frame checksums. Intel hardware and driver execution require a separate encoder run. [Probe](check_writer.c) · [Build rule](client.mk)
