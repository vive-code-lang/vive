# AV1 OBU headers

FFmpeg’s AV1 codec, raw demuxer and container writers share two checked Vive procedures. The first locates an open bitstream unit (OBU) and reads its type and layer IDs. An OBU without a size field spans the remaining input. An explicit size consumes up to eight LEB128 groups, as in FFmpeg 8.1.1. Truncated headers and oversized payloads return invalid data.

The second procedure counts payload bits. Tile groups, frames and tile lists use every bit. Other units remove trailing zero bytes with the standard library’s `byte_trim_end`, then discard the stop bit and its padding. A bit count that exceeds FFmpeg’s signed result returns a range error. FFmpeg owns the packet throughout.

Build the provider from the Vive checkout with a normal `nativeC` compiler and Clang.

```sh
export VIVE_STDLIB="$PWD/core/std"
python3 ports/ffmpeg/av1_obu/build.py /tmp/vive-av1-obu --cc clang-18 --local-exports
```

Apply `ffmpeg.patch` to an FFmpeg 8.1.1 source tree. Add the following options to its normal configuration.

```sh
--cc=clang-18 --enable-version3 --enable-libvive-av1-obu \
  --extra-cflags=-I/tmp/vive-av1-obu --extra-ldflags=-L/tmp/vive-av1-obu
```

The compiler returns each result as a typed C value. It emits C declarations for external callers and lets Clang inline the same procedures in a local build. Omit `--local-exports` to use the external archive. The original pointer form of `vive_av1_obu_header` remains available to existing callers. The registered `extract_extradata` and `remove_extra` filters, raw OBU demuxer, and MP4 and Matroska writers all reach these readers.
