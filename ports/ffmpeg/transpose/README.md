# Registered CPU transpose

`--enable-libvive-transpose` replaces the pixel workers of FFmpeg 8.1.1's registered CPU `transpose` filter with [checked Vive](transpose.vive). Both `ffmpeg -vf transpose` and applications using `avfilter_get_by_name("transpose")` reach this worker. FFmpeg still negotiates formats, allocates frames, forwards passthrough frames, copies properties, swaps the sample aspect ratio, schedules slices and publishes the result. The build without the option uses the original FFmpeg filter, including its platform dispatch. Hardware filters such as `transpose_vulkan` have separate registrations.

The checked procedure accepts one read-only source plane and the writable rows of one output slice. It validates lengths and signed strides before writing, then moves opaque 1-, 2-, 3-, 4-, 6-, 8-, 12- or 16-byte samples through 8×8 tiles. This preserves bit patterns in integer and floating formats. The FFmpeg [adapter](transpose_frame.h) validates all borrowed intervals against their `AVBufferRef`s once per frame, including bottom-up planes. Read-only planes may share storage. Writable spans must be disjoint from every input plane and from each other. The adapter conservatively refuses interleaved writable planes whose enclosing spans overlap even when individual samples do not. A failed worker prevents FFmpeg from publishing the partially built frame.

## Qualification

The [registered results](registered.json) record all 76 matched cases on each stock and candidate path, both an AVFilter graph and the FFmpeg command. They exercise 11 layouts, all four directions, odd sizes, signed and padded rows, threading, passthrough, frame clocks, aspect ratio and color metadata. Four negotiation refusals agree. The unchanged upstream `fate-filter-transpose` and `fate-filter-pixfmts-transpose` pass in both builds.

Stock selects workers only for steps up to eight bytes even though it negotiates larger packed pixels. Two isolated 3×2 stock commands for `rgbf32le` and `rgba128le` exited on SIGSEGV before producing any bytes on the recorded host. For eight negotiated 12- or 16-byte formats, 32 supplemental candidate graph and command cases match an independent pixel oracle. Only the two recorded formats were executed against stock for this fault investigation.

The [safety results](safety.json) cover ordinary and ASan/UBSan clients. Per mode, 18,816 direct slice cases match their pixel oracle, 15 invalid calls preserve both the destination and the output word, and eight invalid frame layouts are refused. Four valid layouts use shared backing storage. Injecting failure, a short view or a short completion count into a real scheduled job produced no output frame. Changing one bit per pixel in the checked source changed all 323 pixels in the registered FFmpeg command. The FFmpeg library objects in these sanitizer tests are the same ordinary objects used by the release client.

## Replay

The FFmpeg pin is `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` (`n8.1.1`). The recorded compiler and runtime are from Vive `fc5d5d5307b5efda65744ae73528238c06740a34`. Start from an FFmpeg archive and a checkout of that compiler with `core/.lake/build/bin/nativeC` already built. From the project root, substitute those two paths below.

```sh
T=ports/ffmpeg/transpose
W=.research-cache/ffmpeg/transpose
python3 "$T/build.py" --archive "$FFMPEG_ARCHIVE" --out "$W" \
  --native-c "$VIVE_COMPILER/core/.lake/build/bin/nativeC" --runtime "$VIVE_COMPILER/core/runtime"
python3 "$T/check.py" --stock "$W/stock" --candidate "$W/vive" \
  --work "$W/check" --report "$W/registered.json"
python3 "$T/safety.py" --work "$W/controls" --stock "$W/stock" --candidate "$W/vive" \
  --native-c "$VIVE_COMPILER/core/.lake/build/bin/nativeC" --runtime "$VIVE_COMPILER/core/runtime" \
  --stock-unsupported --report "$W/ordinary.json"
python3 "$T/safety.py" --work "$W/controls-asan" --stock "$W/stock" --candidate "$W/vive" \
  --native-c "$VIVE_COMPILER/core/.lake/build/bin/nativeC" --runtime "$VIVE_COMPILER/core/runtime" \
  --sanitize --report "$W/sanitized.json"
```

[Benchmark procedure and results](BENCHMARK.md) describe the resident graph comparison. The optional [patch](transpose.patch) carries upstream FFmpeg source context from Stefano Sabatini and Vitor Sessak under [LGPL-2.1-or-later](../upstream/licenses/COPYING.LGPLv2.1). The new Vive pixel procedure uses the project's Apache-2.0 WITH LLVM-exception license.
