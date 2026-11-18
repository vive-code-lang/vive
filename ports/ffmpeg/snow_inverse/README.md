# Snow inverse wavelets and row storage

The encoder reconstructs a whole reference picture. The decoder asks for
successive slices of the picture and recycles coefficient rows once it has
consumed them. Both call the same [Surface scheduler](schedule.vive).

Each decomposition level keeps a cursor and two rows for 5/3 or four for 9/7.
A slice request advances the coarsest level first and reads far enough ahead
to reconstruct the requested output rows. The lift steps mirror neighbors at
picture edges. Each step writes a signed 16-bit result before the next step
uses it, preserving FFmpeg’s rounding and narrowing. [Lifting kernels](kernels.vive)

The [row pool](pool.vive) maps picture row numbers to buffers. A cache miss
takes a buffer from the free stack. Releasing a row returns its buffer to the
stack. Initialization releases the buffers already allocated when a later
allocation fails.

FFmpeg provides allocations, typed row pointers and the DSP callback table.
Its x86 MMXEXT dispatch selects a Surface 9/7 kernel that narrows intermediate
sums to signed 16-bit lanes, just as FFmpeg’s packed instructions do. This
matters when damaged packets produce large residuals. The scalar tails and
portable path use wide sums. Callers can supply their own table to the buffered
API. The [forward transform](../me_wavelet/README.md) handles analysis and
encoder motion scores.

## Qualification

Point `ARCHIVE` to the pinned FFmpeg 8.1.1 source tarball and `OUT` to a scratch directory.

```sh
port=ports/ffmpeg/snow_inverse
python3 "$port/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$port/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$port/check.py" "$OUT/stock" "$OUT/vive" "$OUT/link/libvive_snow_inverse.a"
make -C "$OUT/vive" fate-vsynth1-snow fate-vsynth1-snow-hpel fate-vsynth1-snow-ll \
  fate-vsynth2-snow fate-vsynth2-snow-hpel fate-vsynth2-snow-ll
```

On Apple M5 Max and Intel Xeon Platinum 8573C, the [direct comparison](check.c)
matched nine allocation and reuse cases and 384 complete and incremental
reconstructions. Its 14,966,628 trace bytes include row identities, coefficient
values, scratch rows and 10,662 DSP calls. Six Snow encodes matched stock in
202,946 bytes on each host. File and pipe decoding matched across 144 frames,
including exact input recovery in lossless mode. The Xeon build used Clang 18
with x86 assembly enabled. Its native pass added 384 transform cases and
10,748 DSP calls, bringing the trace to 28,791,994 matching bytes. A separate
[packed arithmetic check](packed_check.c) compared 8,320 horizontal and 8,320
vertical cases directly against FFmpeg’s MMXEXT code on the Xeon and under
Rosetta on M5. It includes
16-bit extrema, odd row widths, untouched memory and scratch contents. Both M5
builds passed the six upstream VSynth cases above.
