# HEVC container records and samples

The MOV, MP4, Matroska and enhanced FLV muxers use the registered `libavformat/hevc.c` entry points to package HEVC. `--enable-libvive-hevc-mux` implements all four in Surface. They convert Annex B samples, read VPS/SPS/PPS data, preserve or remove in-band parameter sets and serialize configuration for both base and enhancement layers. FFmpeg retains its AVIO streams and allocation API. The shared `format-nal` provider can also supply its NAL splitting and emulation-prevention removal. [Record collection](record.vive) · [Parameter syntax](parameters/parameters.vive) · [Serialization](serialize.vive) · [Pinned upstream file](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/hevc.c)

Set `archive` to the pinned FFmpeg archive and `samples` to the FATE sample directory.

```sh
port=ports/ffmpeg/h26x/hevc_mux
build=/tmp/vive-hevc-mux
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" \
  "$samples"/hevc-conformance/{CONFWIN_A_Sony_1,WPP_B_ericsson_MAIN10_2,DSLICE_B_HHI_5}.bit \
  "$samples"/hevc/{mv_nuh_layer_id.bit,hevc-monochrome.hevc}
python3 "$port/parameters/check.py" "$build/stock" "$build/link/libvive_hevc_mux.a" "$samples"
python3 "$port/../mux_remux.py" "$build/stock" "$build/vive" \
  "$samples"/hevc-conformance/{CONFWIN_A_Sony_1,WPP_B_ericsson_MAIN10_2}.bit \
  "$samples"/hevc/{mv_nuh_layer_id.bit,alpha.mp4,multiview.mov,dv84.mov,extradata-reload-multi-stsd.mov}
make -C "$build/vive" SAMPLES="$samples" fate-hevc fate-enhanced-flv-hevc fate-enhanced-flv-hevc-hdr10
```

On Apple M5 Max, the original and Surface parameter readers agreed on 41,178 bit-cursor, status and field comparisons, including 611 distinct complete parameter NALs from FATE, 39,819 byte-prefix truncations of their VPS and PPS units, and malformed SPS controls. The combined mux and NAL providers matched stock on 3,432 AVIO calls and 52,189 trace lines. Across seven public inputs and four container formats, 22 outputs were byte-identical and six requests produced the same muxer refusal. The accepted files also matched on packet metadata and 194 decoded frame checksums. All 182 configured HEVC and enhanced-FLV conformance reports passed. This profile enables the AAC parser and decoder so the enhanced-FLV control preserves the audio packet durations in its reference.
