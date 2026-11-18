# ARM32 RGBA to NV12

The selected ARM32 converter processes two rows of 16 RGBA pixels at a time.
The first block of an irregular width still reads 16 pixels, but advances by
only the remainder. At width 17 the second block therefore starts at pixel 1.
Surface snapshots each input row before it writes that row's luma, then
averages each 2×2 RGB group before computing U and V. That ordering matters
when FFmpeg's input and output share storage. Both coefficient precisions use
the same procedure. [Checked converter](rgba_nv12.vive)

FFmpeg's ARM32 wrapper adds the source slice's row offset to the pointer
already supplied by the caller. The adapter uses those samples wherever
the raw slice or its AVFrame owns them. If only part of a sample is backed,
the original submitted row supplies the missing bytes. Destination writes
stay within the known plane extent. [Adapter](rgba_nv12_adapter.h)

## Compare the registered callbacks

Run the differential on the native ARM32 target, or pass the QEMU command
and matching cross compiler as below. The stock and candidate builds must
contain the ARM32 NEON scaler. The runner compiles native reference objects
with the stock build's own recipes.

```sh
python3 ports/ffmpeg/swscale/arm32/check_reverse.py \
  --stock "$build/stock" --vive "$build/candidate" --link "$build/link" \
  --cc "$arm_cc" --runner "$qemu_arm -cpu cortex-a9"
```

The pristine aligned comparison exercises both precisions, signed pitches,
single and paired rows, three coefficient tables and overlapping planes. The
probe compares all bytes of the shared allocation. On a Cortex-A9, pristine
FFmpeg 8.1.1 faults when its word-aligned luma store receives an unaligned
address. At width 17, even an aligned row makes the second store unaligned.
For that comparison, the runner rebuilds only the two stock assembly objects
with byte-addressable luma stores and records the untouched stock exit
separately. [Reference patch](rgba-store.patch)
