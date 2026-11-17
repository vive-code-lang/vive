# AVC frame-thread handoff

With `--enable-libvive-avc-threads`, the decoder updates frame-thread and user-facing contexts in Surface. It replaces parameter-set references, rebuilds storage when geometry or representation changes, rebases picture identities onto the receiving worker, and carries the POC state forward after reference marking. [Pinned FFmpeg decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_slice.c)

The direct comparison exercises independent sending and receiving decoders with shared parameters, populated picture buffers, self-copy and allocator refusal.

```sh
provider=ports/ffmpeg/h26x/avc_threads
out=/tmp/vive-avc-threads
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
make -C "$out/stock" -f Makefile -f "$PWD/ports/ffmpeg/h26x/service_check.mk" avc-threads-check \
  CHECK_OUT=avc-threads-check CHECK_SOURCE="$PWD/$provider/threads_check.c" CHECK_LIB="$out/link/libvive_avc_threads.a"
"$out/stock/avc-threads-check"
```
