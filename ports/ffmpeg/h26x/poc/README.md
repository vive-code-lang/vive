# H.264 picture order

The H.264 parser and decoder both call `ff_h264_init_poc` to determine a picture’s display order from its frame number and SPS. [order.vive](order.vive) implements all three H.264 picture-order modes, including reference-cycle offsets and frame-number wrap. A field picture updates its own entry in the caller’s two-field array. If a calculated order cannot fit a signed 32-bit result, the caller retains its field array and picture result. The wrap history still advances as it does in the pinned FFmpeg implementation. The same module implements the constrained and intra profile flags.

The combined build enables `--enable-libvive-h264-poc`. The adapter maps each libavcodec field directly to the checked procedure and lends it the original reference-cycle offsets and field pair. To compare the Surface worker with the independent stock functions, use a configured and built stock FFmpeg 8.1.1 directory with H.264 enabled. From the repository root run

```sh
mkdir -p /tmp/vive-poc
PYTHONPATH=ports/ffmpeg python3 -m h26x.poc.build /tmp/vive-poc/link --core "$PWD/core" --no-local-exports
H26X="$PWD/ports/ffmpeg/h26x"
make -C "$FFMPEG_STOCK_BUILD" -f Makefile -f "$H26X/service_check.mk" \
  CHECK_SOURCE="$H26X/poc/check.c" CHECK_LIB=/tmp/vive-poc/link/libvive_h264_poc.a \
  CHECK_OUT=/tmp/vive-poc/poc-check /tmp/vive-poc/poc-check
/tmp/vive-poc/poc-check
```

The differential compares return status, the complete POC history and both caller fields. It exercises the half-period tie in both directions, field pairs, negative and large cycle offsets, zero-length cycles and 32-bit refusals. It also sweeps all profile bytes and all six constraint flags. [Registered decoder and parser changes](ffmpeg.patch)
