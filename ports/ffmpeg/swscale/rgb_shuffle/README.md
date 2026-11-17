# Packed RGB conversion and byte shuffles

The `swscale-rgb-shuffle` package supplies 29 packed RGB converters, nine four-byte permutations and 18 wide or byte-swapped converters in FFmpeg 8.1.1. Disjoint rows use the [checked pixel operations](pixels.vive). When input and output overlap, a store can change the next input. The [ordered worker](alias.vive) follows the grouping and store order of the callback FFmpeg selected at initialization.

For a group that reads all its pixels before any store, the input and output addresses each advance by a fixed step. They cross at most once. The [group transfer](alias_common.vive) visits the two sides in the order that preserves the original input, using one pixel of temporary storage. Codelets that interleave channel reads and stores follow those operations individually.

Public image slices supply whole pixels. The internal byte-count callback has no separate output-capacity parameter. If a partial count would access bytes beyond the declared input or complete output, the adapter converts the complete prefix. The checked footprint and ordered APIs can also reproduce the selected partial transfer when the caller provides its full backing.

RGB555 to RGB565 inserts a zero at the bottom of the green field. RGB444's red/blue exchange preserves FFmpeg's handling of nonzero padding bits. RGB48/64 transforms preserve 16-bit channel bytes or reverse their byte order as requested. X2RGB10 and X2BGR10 ignore the two padding bits and repeat the high bits of each ten-bit sample when expanding to sixteen.

Compare two configured FFmpeg builds with the public API and CLI.

```sh
python3 ports/ffmpeg/swscale/rgb_shuffle/check.py --stock STOCK_BUILD --vive VIVE_BUILD \
  --link VIVE_LINK --runtime core/runtime --cli
```

On each of the Apple M5 Max and Intel Xeon Platinum 8573C, all 56 installed row functions matched stock across scalar and native CPU dispatch. The check compares 2,016 disjoint allocations, 63,396 overlapping allocations and 63,396 backed partial rows. It also exercises 1,904 byte counts with a protected allocation boundary. At the public API it compares 3,900 complete frame allocations and 3,900 visible frames with raw pointers. All 18 three-frame FFmpeg commands produced matching output. [Qualification](check.py) · [Direct row observer](row_probe.c)
