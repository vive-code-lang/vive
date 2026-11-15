# Registered CPU transpose

`--enable-libvive-transpose` replaces the pixel workers of FFmpeg 8.1.1's registered CPU `transpose` filter with [checked Vive](transpose.vive). Both `ffmpeg -vf transpose` and applications using `avfilter_get_by_name("transpose")` reach this worker. FFmpeg still negotiates formats, allocates frames, forwards passthrough frames, copies properties, swaps the sample aspect ratio, schedules slices and publishes the result. The build without the option uses the original FFmpeg filter, including its platform dispatch. Hardware filters such as `transpose_vulkan` have separate registrations.

The checked procedure accepts one read-only source plane and the writable rows of one output slice. It validates lengths and signed strides before writing, then moves opaque 1-, 2-, 3-, 4-, 6-, 8-, 12- or 16-byte samples. Full tiles use checked word loads, lane exchanges and stores. RGB24 uses 4×4 tiles and writes each four-pixel row through a 12-byte window. A two-pixel strip in an 8×8 RGBA tile writes two 32-byte output rows. Partial tiles use a strided row copy. These operations preserve bit patterns in integer and floating formats. The FFmpeg [adapter](transpose_frame.h) validates all borrowed intervals against their `AVBufferRef`s once per frame, including bottom-up planes. Read-only planes may share storage. Writable spans must be disjoint from every input plane and from each other. The adapter conservatively refuses interleaved writable planes whose enclosing spans overlap even when individual samples do not. A failed worker prevents FFmpeg from publishing the partially built frame.

## Qualification

The [registered results](registered.json) record all 76 matched cases on each stock and candidate path, both an AVFilter graph and the FFmpeg command. They exercise 11 layouts, all four directions, odd sizes, signed and padded rows, threading, passthrough, frame clocks, aspect ratio and color metadata. Four negotiation refusals agree. The unchanged upstream `fate-filter-transpose` and `fate-filter-pixfmts-transpose` pass in both builds.

Stock selects workers only for steps up to eight bytes even though it negotiates larger packed pixels. Two isolated 3×2 stock commands for `rgbf32le` and `rgba128le` exited on SIGSEGV before producing any bytes on the recorded host. For eight negotiated 12- or 16-byte formats, 32 supplemental candidate graph and command cases match an independent pixel oracle. Only the two recorded formats were executed against stock for this fault investigation.

The [safety results](safety.json) cover ordinary and ASan/UBSan clients. Per mode, 18,816 direct slice cases match their pixel oracle, 15 invalid calls preserve both the destination and the output word, and eight invalid frame layouts are refused. Four valid layouts use shared backing storage. Injecting failure, a short view or a short completion count into a real scheduled job produced no output frame. Relinking the registered filter against a [checked test export](perturb.vive) that flips one bit after each gray sample changed all 323 pixels in the FFmpeg command. The FFmpeg library objects in these sanitizer tests are the same ordinary objects used by the release client.

## Measured registered graph

On a Linux Xeon Platinum 8573C, the maintained filter took 0.666–0.967× stock time in the six 321×183 cases. At 1280×720 it took 0.886–0.951× for RGB24, 1.212–1.221× for RGBA and 1.448–1.527× for YUV420P. The upstream YUV420P worker used SSE2. These are paired medians for a single graph thread. [Linux measurements, callback observations and clean build](results/linux-x86_64/README.md)

On the Apple M5 Max, the maintained filter at 1280×720 took 0.929× stock time clockwise and 1.062× counterclockwise for RGB24, 0.955× and 1.206× for RGBA, and 0.596× and 0.643× for YUV420P. Every 321×183 case took between 0.478× and 0.617× stock time. These paired medians include frame allocation, filter dispatch and output release in a resident single-threaded graph. On the same 1280×720 RGBA pixels, increasing the input pitch from 5,120 to 5,184 bytes raised the counterclockwise ratio from 1.206× to 1.459×. Output pitch remained 2,880 bytes. The quiet comparison used 12 balanced blocks per case on a shared host without processor affinity. [All comparisons, raw observations and paired intervals](experiments/tiles/README.md)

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

The [first registered comparison](BENCHMARK.md) measures the earlier pixel-dispatch implementation at `536fbd29`. The [row/word experiment](experiments/dispatch/README.md) isolates the first packed algorithm. The optional [patch](transpose.patch) carries upstream FFmpeg source context from Stefano Sabatini and Vitor Sessak under [LGPL-2.1-or-later](../upstream/licenses/COPYING.LGPLv2.1). The new Vive pixel procedure uses the project's Apache-2.0 WITH LLVM-exception license.

The registered filter and its performance study have separate entry points. Use the functional comparison before interpreting timings, and consult [the benchmark registration](BENCHMARK.md) for the frozen workload and admission rules.
