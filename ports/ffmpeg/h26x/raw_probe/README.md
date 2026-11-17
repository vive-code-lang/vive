# Raw AVC, HEVC and VVC format detection

The three Annex B demuxers use their registered `read_probe` callbacks to identify an input with no container or filename extension. Surface scans NAL boundaries, checks header fields, and counts the parameter sets and coded pictures required by each format. AVC follows SPS and PPS references before counting pictures. HEVC requires a VPS, SPS, PPS and IRAP picture. VVC awards partial confidence and raises it when the sets and picture arrive in decoding order. [Probe implementation](annexb.vive)

Build both FFmpeg 8.1.1 executables from the same source archive. The public comparison invokes the original demuxer table on ambiguous, truncated and valid buffers, then asks `ffprobe` and `ffmpeg` to identify and decode raw conformance clips through a pipe.

```sh
P=ports/ffmpeg/h26x/raw_probe
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/vive" \
  "$SAMPLES/h264-conformance/BA1_FT_C.264" "$SAMPLES/hevc/pir.hevc" \
  "$SAMPLES/vvc-conformance/RAP_A_1.bit"
make -C "$OUT/vive" fate-h264 fate-hevc fate-vvc SAMPLES="$SAMPLES"
```
