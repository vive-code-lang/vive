# H.264 CABAC

`--enable-libvive-avc-cabac` wires Surface workers into FFmpeg's registered
software H.264 decoder. [initial.vive](initial.vive) initializes all 1,024
adaptive contexts for each choice of slice and quantizer. AVC and HEVC use
the same mapping from a signed linear model to the initial probability.

[syntax.vive](syntax.vive) reads the interlaced field flag, macroblock skip,
intra type, intra prediction modes, coded block patterns, P/B partition types,
reference index and signed motion delta. It shares the checked arithmetic
decoder with HEVC. Its result carries the new arithmetic registers and number
of input bytes consumed. Adaptive contexts are updated in place. The native
adapter supplies FFmpeg's padded byte span and current slice fields.

Run the checked build with the pinned FFmpeg 8.1.1 source archive. The direct
comparison uses a stock build from the same pin with the software H.264
decoder enabled.

```sh
port=ports/ffmpeg/h26x/avc_cabac
python3 "$port/build.py" vive --out "$out" --archive "$archive"
cc -std=c17 -O2 -DHAVE_AV_CONFIG_H -I"$stock" -I"$stock/src" -I"$out/link" \
   "$port/syntax_check.c" "$out/link/libvive_avc_cabac.a" \
   "$stock/libavcodec/libavcodec.a" "$stock/libavutil/libavutil.a" \
   -lpthread -lm -lz -o "$out/check-syntax"
"$out/check-syntax"
make -s -C "$out/vive" "SAMPLES=$samples" fate-list |
  awk '/^fate-(h264|mov-h264)/' | xargs make -C "$out/vive" "SAMPLES=$samples"
```

The direct test compares complete probability arrays, decoded values,
arithmetic registers, consumed bytes and motion magnitudes. An I_PCM result
ends the arithmetic stream until the decoder initializes the next one.
