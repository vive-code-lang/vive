# HEVC coding-block traversal

The [Surface quadtree](tree.vive) visits the four child blocks in HEVC coding order, clips the traversal at picture edges, inherits quantization state on return, and handles slice termination and coding-unit errors. It carries the current quadrant in two bits per level. The [coding unit](unit.vive) selects skip, intra, PCM and inter prediction, lays out the eight partition shapes, dispatches the transform tree, and fills the skip, QP and depth maps. Entropy, prediction, transform and filter providers plug into the decoder through their ordinary entry points.

Use `--enable-libvive-hevc-cu` with the pinned FFmpeg 8.1.1 source. Run the differential against a built stock decoder, with optional HEVC streams for end-to-end frame comparisons.

```sh
python3 ports/ffmpeg/h26x/hevc_cu/check.py --stock /path/to/stock-build \
  --out /tmp/hevc-coding /path/to/fate-suite/hevc-conformance/TILES_A_Cisco_2.bit
```

The checker compiles FFmpeg’s original quadtree and coding-unit functions against deterministic services. It compares callback order, partition rectangles, state changes, grid contents and the points at which PCM or transform errors return. It also relinks the registered decoder with the Surface implementation and compares decoded frames with stock. On Apple arm64, 3,456 trees with 11,988 leaves matched. Another 3,072 coding units covered all eight partition shapes, including 204 PCM and 708 transform errors. Seven conformance streams produced 294 matching decoded frame records. On the same machine, all 162 configured upstream HEVC conformance references passed both for this provider and for a build combining it with the block syntax, cross-component prediction, slice entry, intra-unit, thread, transform-tree and transform-unit providers.
