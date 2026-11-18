# Built-in JPEG 2000 encoder

The `j2k-encoder` package replaces parts of FFmpeg 8.1.1's registered
`jpeg2000` encoder. Surface writes the JP2 boxes and codestream markers,
centers input samples, codes Tier-1 bitplanes, serializes Tier-2 packets
in all five progression orders, and selects coding passes for each layer.
The C adapter uses the FFmpeg-owned packet, tiles, components and codeblocks.
Tier-1 imports the neighboring geometry package's significant-neighbor
updates and calls FFmpeg's MQ arithmetic coder through its original ABI.
The port's source and distribution notices are in [NOTICE](NOTICE).

The November 17 M5 build used the pinned FFmpeg 8.1.1 source and linked six
Surface roots from `j2kenc.o`. It matched stock packet bytes in 52 cases.
Repeat the comparison with `python3 check.py STOCK_FFMPEG PORTED_FFMPEG results.json`.
It exercises odd image and tile sizes, J2K and JP2, palettes, 8–16-bit
component layouts, all packet orders, stuffing markers and layer rate options.
The direct Tier-1 comparison matched stock state, MQ bytes and flush tails
across 6,144 codeblocks and 154,707 passes. A separate Tier-2 AVCodec fixture
matched 40 encoded packets on M5. The combined encoder has not
been qualified on Xeon at this checkpoint.

FFmpeg still parses layer-rate options, initializes coding and quantization
parameters, allocates and initializes tiles, computes initial layer budgets,
and walks transformed bands and codeblocks in `encode_tile`. Coefficient
gathering and quantization before Tier-1, allocation, cleanup, and frame row
traversal remain in C. The wavelet transform and MQ implementations have
separate packages and validation. The next encoder slice is the band-to-
codeblock traversal and coefficient scaling inside `encode_tile`.
