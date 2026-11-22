# Half-pixel motion prediction

[The Surface kernel](predict.vive) installs the portable implementations of FFmpeg’s 44 HpelDSP put and average callbacks. FFmpeg then selects its architecture-specific workers for supported CPUs. It handles 2-, 4-, 8- and 16-pixel rows, horizontal, vertical and diagonal half-pixel offsets, and both interpolation rounding modes. Each callback passes signed row strides directly. Intersecting field views use a single mutable plane with independent source and destination offsets. The eight-pixel MMXEXT compatibility profile preserves the zero-input bias of its saturating decrement when bit-exact mode is off. The function table preserves upstream’s two-pixel diagonal averaging behavior, which stores the prediction without blending the prior destination.

[check.c](check.c) compares whole destination buffers and padding against FFmpeg’s portable C and native CPU dispatch. The registered `hpel` feature is exercised by the VP3, Theora, VP5 and VP6 original-media FATE tests.

Run the direct comparison with `python3 ports/ffmpeg/hpel/check.py "$STOCK" "$CHECKED_HEADERS"`.

The [packed row](rows.vive) computes eight independent byte lanes at a time for disjoint 8- and 16-pixel blocks. Two-sample interpolation uses the [packed average](../../../core/std/packed-words.md) rounded up or down. Four-sample interpolation widens each byte to 16 bits before summation, adds the rounding bias and packs the results. The scalar worker handles narrow rows, intersecting views and the approximate rounding profile.

For the two block widths, prediction and motion scoring borrow the same pair of rows through checked signed-pitch windows. The interpolation phase fixes the readable padding and whether a second row is needed. Prediction replays the original group order if a grid is short, so every completed group is blended exactly once. The [V360 and MPEG-4 study](../../../benchmarks/studies/ffmpeg/README.md#v360-projection-and-mpeg-4-encoding) measures a complete transcode with and without FFmpeg CPU dispatch.
