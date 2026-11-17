# VP9 raw packet reordering

The registered `vp9_raw_reorder` filter takes VP9 packets in decode order with presentation timestamps. It can emit a packet for decoding before its display time, then emit a two-byte show-existing-frame packet when that frame should appear. Split indexed superframes with `vp9_superframe_split` before feeding them to this filter.

The Surface queue tracks one pending input and eight VP9 reference slots. Several slots can refer to the same frame. Overwriting its last slot triggers a pending display before the replacement can go through. At end of input, the queue selects frames by arrival sequence for decode and by signed timestamp for display. Flush releases every retained reference and resets the sequence. The native adapter lends packet bytes, moves FFmpeg references and translates FFmpeg allocation results and diagnostic messages. [Queue and ownership](order.vive) · [Wire format](wire.vive) · [Public ABI adapter](vp9_reorder_adapter.h)

The public comparison exercises all four profiles, all eight slots, out-of-order and missing timestamps, malformed packets, flush and allocation refusals. Each returned packet is retained through filter close so the client can check its bytes, properties and release callbacks. A refused display while processing a transient input exposes a leak in stock 8.1.1. The Surface queue releases that input and preserves the subsequent packet and error sequence. [Differential test](check.py)

Run against matching stock and Surface-enabled FFmpeg build directories. The optional media argument exercises the public split and reorder chain on upstream’s VP9 segmentation sample.

```sh
python3 ports/ffmpeg/bsf/vp9_raw_reorder/check.py \
  --stock "$STOCK" --vive "$VIVE" --work "$WORK" \
  --media "$SAMPLES/vp9-test-vectors/vp90-2-segmentation-sf-akiyo.webm"
```

The combined media build enables `--enable-libvive-vp9-reorder`. For a separate provider, run `build.py "$PROVIDER" --native "$NATIVEC"`, apply [the registration patch](ffmpeg.patch) to FFmpeg 8.1.1, and add the provider include and library paths at configure time. The default embeds the checked roots into the registered translation unit. `--no-local-exports` links the checked archive separately so its imports can be inspected.

The implementation follows FFmpeg’s `libavcodec/bsf/vp9_raw_reorder.c` under LGPL-2.1-or-later.
