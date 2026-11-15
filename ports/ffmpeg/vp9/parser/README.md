# VP9 picture parser

The registered VP9 parser forwards the complete input packet. Its first byte supplies the profile and whether this is a key picture. An empty packet or a reserved extended profile leaves the previous parser fields in place. The parser accepts all marker values, as FFmpeg does. The separate raw-reorder filter validates the marker when it reads the uncompressed header.

Build the checked classifier, apply the patch to FFmpeg 8.1.1, and enable the provider when configuring FFmpeg. Use absolute paths for the compiler, provider, FFmpeg source and build directory.

```sh
port=ports/ffmpeg/vp9/parser
python3 "$port/build.py" "$PROVIDER" --native "$NATIVEC" --cc clang
git -C "$FFMPEG" apply "$PWD/$port/ffmpeg.patch"
cd "$BUILD"
"$FFMPEG/configure" --cc=clang --enable-libvive-vp9-parser \
  --extra-cflags="-I$PROVIDER" --extra-ldflags="-L$PROVIDER"
make ffmpeg ffprobe
```

By default Clang can inline the checked classifier into the FFmpeg parser. Pass `--no-local-exports` to build.py to use the external archive. The parser follows `libavcodec/vp9_parser.c` by Ronald S. Bultje and Clément Bœsch, licensed under LGPL-2.1-or-later.

Keep `$PROVIDER` absolute before changing into `$BUILD`; otherwise the configure include and library paths resolve from the wrong directory. The parser provider does not replace VP9 frame decoding.
