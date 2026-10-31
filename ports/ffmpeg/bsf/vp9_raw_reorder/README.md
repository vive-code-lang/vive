# VP9 raw packet reordering

The `vp9_raw_reorder` bitstream filter converts VP9 packets from display order to decode order. Vive reads the uncompressed header, writes show-existing-frame packets, and decides when to decode, display, or drain a reference slot. FFmpeg owns the packets, traverses its eight frame pointers, and applies each decision to the live references. The two-byte writer checks the profile, slot and destination before writing.

Build the provider with the normal Vive compiler. Apply the patch to FFmpeg 8.1.1 and configure it with the provider's include and library directories.

```sh
port=ports/ffmpeg/bsf/vp9_raw_reorder
python3 "$port/build.py" "$PROVIDER" --native "$NATIVEC" --cc clang
git -C "$FFMPEG" apply "$PWD/$port/ffmpeg.patch"
cd "$BUILD"
"$FFMPEG/configure" --cc=clang --enable-libvive-vp9-reorder \
  --extra-cflags="-I$PROVIDER" --extra-ldflags="-L$PROVIDER"
make ffmpeg
```

Use absolute paths for `PROVIDER`, `NATIVEC`, `FFMPEG`, and `BUILD`. The default build makes the checked functions visible to Clang in the registered filter. Pass `--no-local-exports` to build.py to use the archive boundary.

The implementation follows FFmpeg's `libavcodec/bsf/vp9_raw_reorder.c` under LGPL-2.1-or-later. The VP9 superframe splitter and merger are separate filters.
