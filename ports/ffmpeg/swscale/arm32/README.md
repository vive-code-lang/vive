# ARM32 direct color conversion

FFmpeg selects the Surface workers through its existing ARM32 NEON dispatcher. NV12, NV21, YUV420P and YUV422P convert to RGBA, BGRA, ARGB and ABGR. The direct RGBA-to-NV12 writer supports both of FFmpeg’s coefficient precisions. Configure with `--enable-libvive-swscale-arm32`. The checked build omits the three corresponding assembly objects.

The forward worker shares the fixed-point color calculation with the other planar converters. Both directions preserve NEON’s tile access order when planes overlap. The adapter exposes the active rows of raw slices and the actual extent of an attached AVBufferRef. This matters for single-line NV12/NV21 destination requests and for the reverse writer, which applies the slice offset a second time. If that extra offset exceeds the input backing, Surface reads the corresponding byte of the submitted row.

Run the checks with separately built FFmpeg 8.1.1 stock and checked trees and the checked archive directory. For a cross build, supply the target C compiler and emulator.

```sh
python3 ports/ffmpeg/swscale/arm32/check.py --stock "$STOCK" --vive "$CHECKED" --link "$LINK" \
  --cc "$ARM_CC" --runner "qemu-arm-static -cpu cortex-a9"
```

The public tests compare returns, pixels, overlapping output allocations and protected slice boundaries. The [reverse callback tests](reverse.md) compare aligned destinations against pristine assembly and exercise odd widths with a separate byte-store control.
