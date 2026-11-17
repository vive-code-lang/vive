# VideoToolbox decoder records

`--enable-libvive-vt-bitstream` runs the portable packet and configuration
writers used by FFmpeg's VideoToolbox receiver in Surface. FFmpeg owns the
compressed sample buffer. Apple's frameworks create the format descriptions,
decode sessions and pixel buffers.

- [Configuration records](records.vive) write AVC and HEVC profile fields and
  serialize the active parameter sets. A shared H.26x writer computes escaped
  NAL sizes and inserts emulation-prevention bytes. The HEVC writer skips empty
  parameter-set slots and writes an array header for each of VPS, SPS and PPS.
- [Sample construction](packet.vive) copies a complete length-prefixed AVC
  packet or appends individual NALs with big-endian lengths. It tracks changes
  to the AVC profile, compatibility and level bytes for session reconfiguration.
- [Output format selection](pixel_format.vive) maps sample depth, chroma and
  alpha to a decoded format available in the build’s CoreVideo SDK.
- [MPEG-4 Visual descriptors](esds.vive) write the ES, decoder configuration,
  decoder-specific and SL entries. FFmpeg includes the three zero-filled bytes
  following the final SL entry in the data passed to CoreFoundation.

Build the registered callbacks on macOS from the same FFmpeg 8.1.1 archive.
The direct check compares the complete configuration records, SPS cache,
allocation results and packet bytes after each registered operation.

```sh
port=ports/ffmpeg/vt_bitstream
python3 "$port/build.py" stock --out "$out" --archive "$archive"
python3 "$port/build.py" vive --out "$out" --archive "$archive"
python3 "$port/check.py" "$out/stock" "$out/vive"
python3 "$port/tests/hardware/check.py" "$out/stock" "$out/vive" \
  "$samples/h264-conformance/BA1_Sony_D.jsv" "$samples/hevc-conformance/CONFWIN_A_Sony_1.bit"
```

The hardware check queries each active VideoToolbox session and compares the
downloaded pixels and frame metadata with stock. [Hardware comparison](tests/hardware/)
