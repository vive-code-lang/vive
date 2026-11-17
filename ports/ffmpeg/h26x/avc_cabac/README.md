# H.264 CABAC

`--enable-libvive-avc-cabac` runs FFmpeg's software H.264 macroblock decoder
through Surface. The driver reads the skip and field flags, decodes I/P/B and
I_PCM blocks, selects prediction and transform sizes, and publishes the
coefficient and quantizer state in decode order. [Macroblock driver](macroblock.vive)

[Probability initialization](initial.vive) sets the 1,024 contexts for a slice.
[Syntax](syntax.vive) and [macroblock modes](mode.vive) share the binary
arithmetic reader with HEVC. [Intra prediction](intra_prediction.vive) and
[inter prediction](prediction.vive) use the same partition shapes and cache
layout as CAVLC. [Residual decoding](residual.vive) reads significance,
last-significant flags, coefficient levels and signs. [Luma scheduling](residual_luma.vive)
selects the 4×4 and 8×8 destinations for all three planes.

The FFmpeg adapter borrows its picture, slice, probability array and
coefficient storage. Each arithmetic worker takes a readable byte span and a
separate nominal end. FFmpeg reserves additional RBSP bytes so it can finish a
damaged macroblock and report how far the cursor overran the slice. The
Surface decoder can observe those same bytes. [Input view](avc_cabac_input.h)

Run the two registered builds against the same FFmpeg 8.1.1 archive.
Use a scratch directory for the builds and a checkout of the upstream
FATE samples for `$samples`.

```sh
port=ports/ffmpeg/h26x/avc_cabac
python3 "$port/build.py" stock --out "$out" --archive "$archive"
python3 "$port/build.py" vive --out "$out" --archive "$archive"
python3 "$port/syntax_check.py" "$out/stock" "$out/link/libvive_avc_cabac.a"
python3 "$port/damage_check.py" "$out/stock/ffmpeg" "$out/vive/ffmpeg"
make -s -C "$out/vive" "SAMPLES=$samples" fate-list |
  awk '/^fate-(h264|mov-h264)/' | xargs make -C "$out/vive" "SAMPLES=$samples"
```

The syntax comparison checks every probability byte, the arithmetic registers,
the returned values and the cursor after each observation. The damage test
compares diagnostics, output metadata and decoded planes. It runs the public
decoder twice with different initial contents for the destination planes
because concealment can leave parts of a damaged picture untouched.
