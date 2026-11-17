# H.264 slice filtering and execution

The [filter parameters](parameters.vive) read the slice’s deblocking mode and signed alpha/beta offsets. An invalid value leaves the original error fields and bit cursor visible to the caller. The same module applies FFmpeg’s discard levels, fast slice-threading setting and cross-slice deferral policy.

The [slice queue](queue.vive) computes each decode job’s next macroblock boundary, invokes the FFmpeg executor, and revisits deferred rows in their original order. The ordinary single-slice path calls the native decoder job directly. The FFmpeg thread API and per-slice decoding are shared services. The [slice deblocking module](../avc_filter_slice/README.md) consumes the resulting rows.

Set `FFMPEG_STOCK_BUILD` to a built, independent FFmpeg 8.1.1 tree with H.264 enabled. The focused test compares bit cursor and output fields across valid and refused filter headers, and compares multiple slice queues with the stock executor. It covers duplicate and unordered slice starts, hardware early returns and postponed rows.

```sh
export PYTHONPATH=ports/ffmpeg
H26X="$PWD/ports/ffmpeg/h26x"
O=/tmp/vive-avc-control
python3 -m h26x.avc_filter_control.build vive --archive "$FFMPEG_ARCHIVE" --out "$O" --core "$PWD/core"
make -C "$FFMPEG_STOCK_BUILD" -f Makefile -f "$H26X/service_check.mk" \
  CHECK_SOURCE="$H26X/avc_filter_control/check.c" CHECK_LIB="$O/link/libvive_avc_filter_control.a" \
  CHECK_OUT="$O/check-control" "$O/check-control"
"$O/check-control"
```
