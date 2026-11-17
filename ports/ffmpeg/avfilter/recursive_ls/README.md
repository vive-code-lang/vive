# Recursive least-squares audio filter

FFmpeg’s `arls` learns a separate finite impulse response filter per channel from an input and a desired audio stream. It accepts planar float or double. The output can be the input (`i`), desired signal (`d`), desired minus estimate (`o`), input minus estimate (`n`), or estimate (`e`). Disabling the filter on its timeline forwards the input while its coefficients and covariance continue to update.

[The sample worker](samples.vive) owns the history, filter estimate, gain, coefficients and covariance. The FIR uses the [shared libavutil reduction](../../avutil/float_dsp/dot.vive) selected for the negotiated precision and CPU. The gain denominator consumes each projected row in order. The subsequent covariance update reads independent row projections.

[The frame module](frames.vive) sizes the state banks and initializes each covariance diagonal. The [paired-frame code](../paired_frames.vive) matches input frames, schedules independent channels, and propagates timestamps and EOF. The [native adapter](rls_adapter.h) borrows the FFmpeg audio planes in place.

## Startup for unaligned orders

FFmpeg 8.1.1 rounds the filter order up to a multiple of 16 and starts its ring cursor at that padded size minus one. Its first coefficient copy starts at `order - cursor`. For example, order 17 starts at coefficient −14. Orders congruent to 0 or 15 modulo 16 stay inside the allocation and can be compared directly with upstream. At other orders, the Surface filter zeroes the unavailable prefix and copies every valid coefficient. The [reference patch](warmup-reference.patch) applies this change to a separate upstream test build.

## Run the comparison

From the repository root, supply the pinned FFmpeg 8.1.1 archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.recursive_ls.build stock --out /tmp/rls --archive ffmpeg.tar.gz
python3 -m avfilter.recursive_ls.build vive --out /tmp/rls --archive ffmpeg.tar.gz
python3 -m avfilter.recursive_ls.check /tmp/rls/stock /tmp/rls/vive --out /tmp/rls/comparison
```

The checker reports which graph traces matched untouched FFmpeg and which matched the bounded startup reference. It also compares output bytes, frame checksums, option changes and refusals through the registered executables.
