# AVC picture storage

With `--enable-libvive-avc-frames`, the decoder acquires and releases pictures, sizes frame and slice scratch storage, places decoded-picture table offsets, and colors concealment planes in Surface. Frame buffers, references and hardware-private allocations use the FFmpeg services that own them. The color worker preserves the high-depth first-row byte count before replicating the complete row. [Pinned FFmpeg decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_slice.c)

The direct comparison exercises allocation refusal, repeated scratch resizes and complete positive- and negative-stride plane allocations.

```sh
provider=ports/ffmpeg/h26x/avc_frames
out=/tmp/vive-avc-frames
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
make -C "$out/stock" -f Makefile -f "$PWD/ports/ffmpeg/h26x/service_check.mk" avc-frames-check \
  CHECK_OUT=avc-frames-check CHECK_SOURCE="$PWD/$provider/frames_check.c" CHECK_LIB="$out/link/libvive_avc_frames.a"
"$out/stock/avc-frames-check"
```
