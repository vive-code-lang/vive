# Packed RGB conversion and byte shuffles

The `swscale-rgb-shuffle` package replaces 29 packed RGB converters, nine four-byte permutations, and 18 wide or byte-swapped converters in FFmpeg 8.1.1. The same three Surface workers serve the registered callbacks and direct conversion functions. FFmpeg still selects the source and destination formats, slices, and strides. For rows with overlapping input and output or incomplete raw pixels, the adapters retain the selected FFmpeg implementation. [Surface rows](rows.vive) · [Adapter](swscale_rgb_shuffle_adapter.h)

RGB555 to RGB565 inserts a zero at the bottom of the green field. RGB444's red/blue exchange preserves FFmpeg's handling of nonzero padding bits. RGB48/64 transforms preserve 16-bit channel bytes or reverse their byte order as requested. X2RGB10 and X2BGR10 ignore the two padding bits and repeat the high bits of each ten-bit sample when expanding to sixteen.

With configured FFmpeg builds, run:

```sh
python3 ports/ffmpeg/swscale/rgb_shuffle/check.py --stock STOCK_BUILD --vive VIVE_BUILD \
  --link VIVE_LINK --runtime core/runtime --cli
```

On Apple M5 Max and Intel Xeon Platinum 8573C, each host matched 2,016 direct row allocations and 3,900 public `sws_scale` frame allocations across scalar and native CPU dispatch, including odd widths, signed and padded strides, split slices and destination canaries. Every direct row took its checked success exit. Each CPU setting used the low-depth worker 522 times, the wide worker 324 times and the byte permutation worker 162 times. All 18 three-frame `ffmpeg` command comparisons matched on each host. [Qualification](check.py) · [Direct row observer](row_probe.c)
