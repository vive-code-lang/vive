# AVC decoder context

With `--enable-libvive-avc-slice-context`, FFmpeg runs its AVC format negotiation, crop selection, parameter activation and slice-context initialization in Surface. [Pinned H.264 decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_slice.c#L786)

[format.vive](format.vive) orders compiled hardware formats and the software format for the picture’s chroma, depth, colorspace and range. It preserves the current format when the caller permits it. The decoder calls FFmpeg’s negotiated format callback with that order. Container cropping may remove the trailing partial macroblock when the coded and requested dimensions align.

[context.vive](context.vive) decides when to retain or flush a decoder context after a parameter-set change. It publishes grid dimensions and color metadata, sets aspect and timing, initializes DSP tables and binds per-slice storage. Allocator errors and invalid parameters unwind through FFmpeg’s table-release service. The DSP initializers remain the common entry points for the decoder and other callers.

From the repository root, build the stock and registered variants against the pinned source archive and run both differentials.

```sh
provider=ports/ffmpeg/h26x/avc_slice_context
out=/tmp/vive-avc-slice-context
for mode in stock vive; do
  python3 "$provider/build.py" "$mode" --out "$out" --archive "$archive" --core core --native "$PWD/core/.lake/build/bin/nativeC"
done
lib="$out/link/libvive_avc_slice_context.a"
python3 "$provider/format_check.py" "$out/stock" "$lib"
make -C "$out/stock" -f Makefile -f "$PWD/ports/ffmpeg/h26x/service_check.mk" avc-slice-context-check \
  CHECK_OUT=avc-slice-context-check CHECK_SOURCE="$PWD/$provider/context_check.c" CHECK_LIB="$lib"
"$out/stock/avc-slice-context-check"
```

The format check compares every build-time device combination, including candidate order and callback reuse. The context check uses opened FFmpeg decoders with one or two slice workers, changes the active SPS and injects allocation failures. It compares return values, published metadata, layout, DSP selection and per-worker state.
