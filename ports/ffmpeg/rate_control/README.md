# MPEG rate control

Surface reads and writes pass statistics, evaluates the quantizer equation, plans the bit budget across pictures and chooses each picture's quantizer. The plan includes the blur window, per-type limits, buffer fullness and macroblock masking. The C adapter accesses FFmpeg's encoder structures and passes expressions to its evaluator. The existing encoders produce the bitstream.

From the repository root, compare the configured stock and Vive trees with

```sh
python3 ports/ffmpeg/rate_control/check.py "$OUT/stock" "$OUT/vive"
```

The private probes compare full histories, including failures while loading or allocating pass statistics, and the inputs and effects of each quantizer equation. The public test encodes 36 changing frames through MPEG-1, MPEG-2 and MPEG-4 with one-pass and two-pass settings. It compares the first-pass statistics and elementary streams byte for byte.
