# XEVE encoder adapter

Surface owns FFmpeg’s encoder configuration, option precedence, input-plane handoff, delayed frames, draining and packet metadata. It calls XEVE to perform the compression. The FFmpeg bindings pass borrowed planes to XEVE and obtain storage for the returned packet. [Configuration](config.vive) · [Frame and packet handling](encoder.vive) · [Pinned FFmpeg implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/libxeve.c)

The provider builds without an installed encoder. To run the registered encoder, put XEVE’s pkg-config file and shared library on the build and runtime paths. The upstream and Surface comparisons on Apple M5 Max used native XEVE 0.7.1 and XEVD 0.8.0. Fifteen encode histories produced identical packet bytes, timestamps, side data, diagnostics and drain results. They covered 96 packets and 86 reference-decoded frames. The direct initialization control matched all 8,210 configurations, including 5,244 refusals.

```sh
port=ports/ffmpeg/h26x/evc_xeve
build=/tmp/vive-evc-xeve
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" --xevd "$xevd_app"
make -C "$build/stock" -f Makefile -f "$PWD/$port/config_check.mk" \
  check-xeve-config CHECK_LIB="$build/link/libvive_evc_xeve.a"
```

XEVE documents 8- and 10-bit input and 10- and 12-bit internal codec depth. Overriding internal depth to 8 through the opaque option dictionary reproduced a crash in XEVE’s picture padding with both stock and Surface. Ordinary 8-bit input passed. A separate nine-input, one-B-frame case reproduced a native drain error after eight output packets in both builds. [XEVE 0.7.1 options](https://github.com/mpeg5/xeve/blob/fe229fec19e14907c60d65626ebd59f41517d9b3/app/xeve_app_args.h)
