# HEVC decoder configuration

`--enable-libvive-hevc-hvcc` installs the Surface reader for configuration records and Annex B extradata. It feeds the existing HEVC packet splitter and parameter-set readers, preserving the stream’s NAL-length width, partial updates from earlier arrays and FFmpeg’s error-recognition setting. The HEVC software decoder also uses Surface to apply new extradata and publish the first available SPS or updated SEI properties. [Record reader](configuration.vive) · [Decoder reload](decoder.vive) · [Pinned upstream reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/hevc/parse.c)

```sh
port=ports/ffmpeg/h26x/hevc_hvcc
build=/tmp/vive-hevc-hvcc
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" \
  "$samples/hevc-conformance/CONFWIN_A_Sony_1.bit" \
  "$samples/hevc-conformance/WPP_B_ericsson_MAIN10_2.bit" \
  "$samples/hevc-conformance/DSLICE_B_HHI_5.bit"
make -C "$build/vive" SAMPLES="$samples" fate-hevc
```

On Apple M5 Max, the client matched stock on 3,094 configurations and 2,630 diagnostics. It compares return codes, framing state, parsed parameter sets and SEI after each request, including truncated arrays, strict and tolerant errors, version-zero records and context reuse. All 178 configured HEVC FATE reports passed. Android MediaCodec uses the same reader and was not run on this host.
