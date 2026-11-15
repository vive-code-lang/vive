# ProRes picture parser

Vive reads the ProRes frame header and selects the dimensions, field layout and pixel format. The shared checked `word_round_mask` function rounds the coded dimensions to macroblock boundaries. A recognized frame can still have an unknown codec tag, interlace mode or pixel format.

FFmpeg applies the recognized fields and preserves the rest of the previous parser state. Every call forwards the original packet.

Build the provider, apply the patch to FFmpeg 8.1.1 and enable it in the normal build. Use absolute paths for the compiler, provider, FFmpeg source and build directory.

```sh
port=ports/ffmpeg/prores/parser
python3 "$port/build.py" "$PROVIDER" --native "$NATIVEC" --cc clang
git -C "$FFMPEG" apply "$PWD/$port/ffmpeg.patch"
cd "$BUILD"
"$FFMPEG/configure" --cc=clang --enable-libvive-prores-parser \
  --extra-cflags="-I$PROVIDER" --extra-ldflags="-L$PROVIDER"
make ffmpeg ffprobe
```

The normal provider lets Clang inline the checked procedure into the registered parser. Pass `--no-local-exports` to build.py to use the separately linked archive. The implementation follows FFmpeg's `libavcodec/prores_parser.c` under LGPL-2.1-or-later. ProRes RAW has a separate codec and parser.
