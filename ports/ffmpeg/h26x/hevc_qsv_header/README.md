# Quick Sync HEVC fallback header

When Intel's encoder returns an SPS/PPS without a VPS, FFmpeg calls `generate_fake_vps`. Surface reads the SPS NAL header, calls the shared SPS parser, projects its temporal layers and timing into a one-layer VPS, and calls the public VPS writer. It escapes the resulting RBSP, prepends its NAL to the original extradata and keeps FFmpeg's zero padding. FFmpeg supplies the shared NAL/SPS readers, allocator, diagnostic logger and context fields. [Surface implementation](header.vive) · [FFmpeg ABI adapter](qsv_header_adapter.h)

The stock byte-stream writer stops when a complete write will no longer fit in its 128-byte NAL buffer. Surface treats an emulation-prevention triple as one write. When replacing the extradata, the adapter allocates the new padded buffer before releasing FFmpeg's old buffer. A failed allocation leaves the original pointer, size and contents available to the caller.

Build both configurations and run the shared VPS and QSV caller probe from the repository root. Set `ARCHIVE` to the pinned FFmpeg 8.1.1 source archive, `OUT` to a build directory and `FATE_SAMPLES` to the FFmpeg conformance corpus.

```sh
python3 ports/ffmpeg/h26x/hevc_qsv_header/build.py stock --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/h26x/hevc_qsv_header/build.py vive --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/h26x/hevc_vps_writer/check.py "$OUT/stock" "$OUT/vive" \
    clip.hevc --fate-samples "$FATE_SAMPLES"
```

With oneVPL and `hevc_qsv` enabled, the probe invokes the registered encoder's compiled translation unit. Without a QSV device backend, it compiles the same pinned CPU helper around the real FFmpeg libraries. It compares SPS/PPS conversion, errors, buffer ownership, complete padded extradata and decoded frames after header replacement. [QSV probe](../hevc_vps_writer/check_writer.c) · [Differential fixtures](../hevc_vps_writer/check.py)
