# Raw video format detection

The raw video demuxers identify an input without a container or filename extension through their registered `read_probe` callbacks. For AVC, HEVC and VVC, Surface scans NAL boundaries and checks which parameter sets and coded pictures are present. AVC follows SPS and PPS references before counting pictures. HEVC requires a VPS, SPS, PPS and IRAP picture. VVC awards partial confidence and raises it when the sets and picture arrive in decoding order. [AVC, HEVC and VVC probes](annexb.vive)

MPEG-1/2 detection checks sequence and quantizer-matrix markers, picture counts and slice ordering. It distinguishes video elementary streams from their enclosing system packets. VC-1 checks Advanced Profile sequence headers and entry points before counting coded pictures. Both use the shared start-code scanner. [MPEG and VC-1 probes](startcodes.vive)

H.261 checks the sequence of group numbers at any bit alignment. H.263 checks picture markers, temporal references, format changes and group ordering. MPEG-4 Visual distinguishes object layers, pictures and reserved codes. [Picture-header probes](pictures.vive)

Build both FFmpeg 8.1.1 executables from the same source archive. The public comparison invokes the original demuxer table on ambiguous, truncated and valid buffers, then asks `ffprobe` and `ffmpeg` to identify and decode raw conformance clips through a pipe.

```sh
P=ports/ffmpeg/h26x/raw_probe
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
for codec in h261 h263; do
  "$OUT/stock/ffmpeg" -v error -i "$SAMPLES/h264-conformance/BA1_FT_C.264" \
    -vf scale=176:144 -frames:v 6 -c:v "$codec" -f "$codec" "$OUT/probe.$codec"
done
python3 "$P/check.py" "$OUT/stock" "$OUT/vive" \
  "$SAMPLES/h264-conformance/BA1_FT_C.264" "$SAMPLES/hevc/pir.hevc" \
  "$SAMPLES/vvc-conformance/RAP_A_1.bit" "$SAMPLES/vc1/SA00040.vc1" "$SAMPLES/mpeg2/sony-ct3.bs" \
  "$OUT/probe.h261" "$OUT/probe.h263" "$SAMPLES/mpeg4/demo.m4v"
make -C "$OUT/vive" fate-h264 fate-hevc fate-vvc fate-vc1 fate-mpeg4 fate-mpeg2-field-enc \
  fate-mpeg2-ticket186 fate-mpeg2-ticket6677 SAMPLES="$SAMPLES"
```
