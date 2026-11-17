# MPEG-4 ALS block Gilbert–Moore decoding

ALS encodes the high parts of some residuals using an adaptive arithmetic interval and one of 16 cumulative frequency distributions. The decoder reads an 18-bit starting value and carries the high, low and current code value across all subblocks. Each symbol narrows the interval, then reads enough bits to normalize it. The 16-bit rewind at the end leaves the raw low bits and Rice escapes for the ALS block reader. [Arithmetic decoder](decode.vive) · [Cumulative frequencies](frequency.vive)

Four cache banks accelerate symbol lookup. The first three are dedicated to deltas zero through two. Deltas three through five retune the last bank. The checked FFmpeg registration allocates and releases the same two buffers in the same order as stock. [Allocation lifecycle](storage.vive) · [Registered API](host.h)

Enable `--enable-libvive-als-bgmc` in the combined build. To compare a checked decoder with the pinned, separately compiled original, run:

```sh
python3 ports/ffmpeg/als/bgmc/check.py /path/to/stock-ffmpeg-8.1.1
```

The oracle compares symbols, the cursor, all cache bytes and tags, each arithmetic state, empty and short logical inputs, and allocator cleanup. It exercises zero-filled, one-filled, alternating, sparse and seeded packets, including nonzero padding and both byte orders. The official executable target is `fate-als`.

The probability distributions and arithmetic algorithm are derived from FFmpeg's block Gilbert–Moore decoder, copyright 2010 Thilo Borgmann, under LGPL-2.1-or-later.
