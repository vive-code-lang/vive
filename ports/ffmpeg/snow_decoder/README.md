# Snow video decoder

FFmpeg registers the Surface decoder through its original `AVCodec` API.
The [frame driver](frame.vive) updates the picture header, decodes the block
quadtree and expands coefficient bands far enough for the inverse wavelet to
reconstruct each macroblock row. It blends predictions, releases the rows and
returns the frame reference.

- [Entropy](entropy.vive) reads bits, signed symbols and run codes. It reuses
  the FFV1 transition table builder and implements Snow’s virtual zero bytes
  at end of input.
- [Headers](header.vive) apply keyframe resets, inter-frame deltas, chroma
  sampling, reference counts, filter coefficients and per-band quantization.
- [Coefficients](coefficients.vive) use neighboring samples and the coarser
  parent band to decode sparse runs, expand rows and reconstruct coefficient values.
- [Blocks](blocks.vive) and [prediction](../snow_motion/picture.vive) decode motion trees,
  overlapping block windows, debug pictures and motion-vector side data.

FFmpeg provides frame allocation and side-data storage. The decoder shares
[picture state](../snow_context/README.md), [motion prediction](../snow_motion/README.md)
and [inverse wavelets and row storage](../snow_inverse/README.md). Snow’s
encoder has a separate registration.

## Qualification

Point `ARCHIVE` to the pinned FFmpeg 8.1.1 tarball and `OUT` to a scratch directory.

```sh
port=ports/ffmpeg/snow_decoder
python3 "$port/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$port/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$port/check.py" "$OUT/stock" "$OUT/vive" "$OUT/link/libvive_snow_decoder.a"
```

The [packet check](packet_check.c) injects damage after demuxing. On Apple M5
Max and Intel Xeon Platinum 8573C, 85 sequences matched stock across 824
decoded frames, 186 packet errors and 31,076 motion vectors. The CLI matched 120 clean file and pipe frames in
grayscale, 4:1:0, 4:2:0 and 4:4:4, including exact lossless recovery.
The [direct comparisons](check.py) cover 122,880 range-coder events, 1,536
picture headers, 3,072 sparse bands, 1,536 block trees and 768 pictures.
Both hosts passed all nine Snow VSynth FATE references. Two damaged 9/7 streams
on native x86 exercise the packed rounding in the shared inverse transform.
