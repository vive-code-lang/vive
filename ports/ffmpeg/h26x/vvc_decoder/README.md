# VVC decoder and delayed pictures

[VVC’s four registered callbacks](driver.vive) open the coded-bitstream reader and frame workers, submit packets, return delayed pictures, flush references and release partially initialized state. The decoder tracks an unsigned 64-bit picture count separately from the number of occupied frame contexts. While draining, it waits for the oldest submitted picture, then asks the decoded-picture buffer for any remaining output. [The native adapter](adapter.h) calls FFmpeg’s CBS, worker, buffer and optional hardware services.

The [native control](native-queue.patch) corrects two FFmpeg 8.1.1 defects alongside Surface. A failed software submission or hardware end-frame callback used to return the input packet size because the branch assigned the result of a comparison to the status variable. Large picture counts also narrowed to a signed index. With five contexts, decode order 2,147,483,651 could select a location before the array. The checked queue computes each slot modulo its capacity and preserves submission errors.

```sh
python3 ports/ffmpeg/h26x/vvc_decoder/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_decoder/build.py vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_decoder/check.py "$build/stock" "$build/vive" \
  --vvc "$samples/vvc-conformance/RAP_A_1.bit"
make -C "$build/vive" SAMPLES="$samples" fate-vvc
```

The test invokes the registered codec callbacks against controlled services, compares normal histories with the original and checks the two defects against corrected native code. Real streams exercise single-worker and multiworker operation with ordinary and low-delay output.
