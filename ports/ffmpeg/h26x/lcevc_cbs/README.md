# LCEVC coded bitstreams

[lvcc.vive](lvcc.vive) splits LVCC arrays and Annex B packets using the common
NAL service. [units.vive](units.vive) reads and writes supported NAL types and
retains the input for encoded-data blocks. [blocks.vive](blocks.vive) owns
block insertion, iteration, deletion and destruction. FFmpeg holds the typed
block structures and exposes its reference-counted allocations. Field syntax
inside a process block is a separate reader/writer.

The pinned native implementation writes before the logical list when the
high-level append call receives position `-1`. It also drops an extension-data
reference without releasing it when deleting a block. Surface returns the
effective insertion slot and releases both owned references on deletion.
[The native fixes](native-block-ownership.patch) correct both behaviors for
builds using the original implementation.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.lcevc_cbs.build /tmp/lcevc-cbs/link
python3 ports/ffmpeg/h26x/lcevc_cbs/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES/lcevc/8bit_2D.lcevc" "$FATE_SAMPLES/lcevc/8bit_2D_vui.lcevc"
```

Enable `lcevc_metadata` in both builds and `--enable-libvive-lcevc-cbs` in
the Surface build. The checker exercises all four subsequent-packet length
widths, corrupt and truncated LVCC arrays, CBS read/write, registered bitstream
filter sessions and list ownership. It observes the original native failures
with a live guard row and a counted finalizer, then checks the corrections in
both native and Surface code.
