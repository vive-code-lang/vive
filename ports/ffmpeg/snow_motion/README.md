# Snow motion compensation

Snow predicts an inter block from a motion vector with sixteenth-sample precision. The Surface predictor takes the reference from FFmpeg, extends the picture edge when the filter needs it, and tiles square and rectangular blocks with the registered quarter-pixel callbacks. Other phases use Snow's own fractional filter. An intra block fills its plane with the signaled color. [Block prediction](block.vive) · [Fractional filter](motion.vive)

The filter computes the half-pixel samples that the selected phase needs. Snow can signal four symmetric tap coefficients or use its fixed six-tap filter. At the diagonal, the second pass reads the signed, unrounded horizontal result. The selected phase then mixes two half-grid samples or interpolates between four. Snow's encoder sometimes puts the source edge and destination side by side in one allocation. The worker borrows that allocation once and preserves the original read/write order.

Overlapped block motion compensation blends four predictions using the four quadrants of a weight table. The encoder subtracts the result from the signed transform row. The decoder adds the residual, rounds, clips and writes output pixels. FFmpeg supplies the frame, slice buffer and dispatch tables. [Pixel and slice-buffer bindings](snow_motion_adapter.h) · [FFmpeg registration](ffmpeg.patch)

The [picture scheduler](picture.vive) visits the four blocks touching each
window, reuses equal predictions, clips the window at frame edges and blends
into either a contiguous plane or the decoder’s buffered rows. The encoder
uses the same window to construct and score trial predictions.

```sh
port=ports/ffmpeg/snow_motion
python3 "$port/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$port/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$port/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" fate-vsynth1-snow fate-vsynth1-snow-hpel fate-vsynth1-snow-ll
```

The direct comparison runs the pinned FFmpeg functions on 20,480 fractional blocks, 2,048 shared-plane blocks, 3,200 complete predictions and 1,200 overlapping reconstructions. Cases include all 256 fractional positions, signed strides, custom taps, actual source/destination overlap, edge extension, rectangular blocks and both residual directions. All nine upstream Snow encode/decode references matched on M5 and Xeon. On Xeon the selected overlap callback was also checked after CPU feature dispatch. The direct comparison passed on big-endian PowerPC64 Linux under QEMU 8.2.2. [Direct comparison](check.c) · [Runner](check.py)
