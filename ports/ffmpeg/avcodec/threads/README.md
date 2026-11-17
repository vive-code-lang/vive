# Codec thread selection and job dispatch

`--enable-libvive-codec-threads` runs FFmpeg's thread selection in [admission.vive](admission.vive). It accounts for codec capabilities, the requested mode, low-delay operation and chunked input. The same module walks the upstream mutex and condition layout and records which objects must be destroyed if construction stops early.

The [slice adapter](slice.vive) routes both AVCodecContext execution APIs and the optional main-thread action through the shared slice pool. The [serial executor](serial.vive) calls jobs in order and preserves per-job return values, signed argument strides and the native SIMD cleanup at the API boundary. It is also used by builds without thread support.

The decoder [frame workers](../threadframe/README.md) and the [shared slice pool](../../avutil/slicethread/README.md) have their own registration options. Enable all three to exercise the complete threading path.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-codec-threads
for mode in stock vive; do
  python3 -m avcodec.threads.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
done
python3 -m avcodec.threads.check "$w/stock" "$w/vive"
```

The direct comparison covers mode selection, warnings, failed native lock construction, serial callbacks, lane indices, signed and zero strides, and changing the optional main callback between batches.
