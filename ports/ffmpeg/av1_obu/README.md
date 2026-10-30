# AV1 OBU headers

FFmpeg’s AV1 packet reader calls this checked Vive procedure to locate an open bitstream unit (OBU) and read its type and layer IDs. An OBU without a size field spans the remaining input. An explicit size consumes up to eight LEB128 groups, as in FFmpeg 8.1.1. The procedure returns an error when the header is truncated or its payload extends past the input. FFmpeg keeps ownership of the packet and its data.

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

The local build lets Clang inline the checked reader into `ff_av1_extract_obu`. Omit `--local-exports` to use the same procedure through the external archive. The registered `extract_extradata` and `remove_extra` filters both reach this parser.
