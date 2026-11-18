# Built-in JPEG 2000

The combined FFmpeg build runs the native `jpeg2000` decoder through the Surface [frame driver](decoder/frame.vive). It reads either a codestream or a JP2 file. On a successful packet it publishes the picture after FFmpeg joins the tile jobs. On failure it releases the initialized components and packed headers. The public codec name and packet API stay the same.

| Stage | Implementation |
|---|---|
| Identify the stream and read its main and tile headers | [Boxes and markers](markers/README.md) |
| Set the component, precinct and codeblock rectangles | [Tile layout](decoder/layout.vive) and [shared geometry](geometry/README.md) |
| Recover packet boundaries, inclusion trees, lengths and segment data | [Tier-2 packet reader](packets/) |
| Reconstruct coefficient planes | [Tile traversal](decoder/blocks.vive), [MQ coder and bit planes](tier1/README.md), [HT decoder](ht/) |
| Apply the inverse transform and write the picture | [Wavelets](wavelet/), [component transform](decoder/mct.vive), [pixel output](decoder/output.vive) |
| Write a new codestream | [Encoder](encoder/README.md) |

FFmpeg owns the public structures, input storage, image buffers, thread pool, allocation, logging and CPU dispatch. The adapters bind these objects to the checked workers. The scalar color transform uses Surface. Architecture-specific overrides run when FFmpeg selects them. The encoder retains native operations described in its guide. The external OpenJPEG implementation is a separate codec.

## Compare with stock

Build both arms with the [combined builder](../upstream/media.md). These commands run from the repository root.

```sh
python3 ports/ffmpeg/jpeg2000/check.py --stock "$OUT/stock/ffmpeg" --vive "$OUT/vive/ffmpeg" \
  --samples "$SAMPLES" --output "$OUT/media.json"
python3 ports/ffmpeg/jpeg2000/decoder/check.py "$OUT/stock" "$OUT/vive"
make -C "$OUT/vive" -j "$JOBS" SAMPLES="$SAMPLES" fate-jpeg2000dec
```

With the registered packages on M5 Max and Xeon Platinum 8573C, all 144 CLI cases matched, including ISO/ITU codestreams, D-Cinema MXF, reductions, tiled encodes and damaged packets. The public client compared 498,300 transcript bytes over 1,092 packets. It sends a valid image after each strict or permissive marker test in the same context. Both arms produced 546 pictures, 221 errors and 433,664 bytes of pixel data. All 15 targets in `fate-jpeg2000dec` passed on each host. These tests cover the software codec and its configured dispatch.
