# AVC field start

With `--enable-libvive-avc-field`, the slice decoder starts pictures and pairs complementary fields through [field.vive](field.vive). It schedules frame-progress notifications, inserts missing reference frames, copies or grays a missing picture, initializes the accessible macroblock rows, and updates picture-order counts, memory-management operations and recovery state. Frame-thread buffers, waiting and decoded-picture references use FFmpeg’s native services. [Pinned H.264 decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_slice.c#L1396)

Build both configurations from the same pinned source archive. The direct check compares four successive frame or field starts, including reference gaps, reversed or missing fields and a denied picture buffer. It records scalar state, map contents, references and picture identities after each transition.

```sh
provider=ports/ffmpeg/h26x/avc_field
out=/tmp/vive-avc-field
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
make -C "$out/stock" -f Makefile -f "$PWD/ports/ffmpeg/h26x/service_check.mk" avc-field-check \
  CHECK_OUT=avc-field-check CHECK_SOURCE="$PWD/$provider/field_check.c" CHECK_LIB="$out/link/libvive_avc_field.a"
"$out/stock/avc-field-check"
```
