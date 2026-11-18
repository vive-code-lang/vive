# JPEG 2000 packets and parser

The FFmpeg 8.1.1 feature `--enable-libvive-j2k-packets` connects the built-in
JPEG 2000 decoder and incremental parser to checked Surface. The decoder reads
stuffed packet bits, traverses inclusion and zero-bit-plane tag trees, selects
tile and packed-header streams, divides Tier-1 and HT passes into segments, and
copies codeblock payloads with their termination offsets. The five progression
orders and POC entries schedule those packets. The parser follows raw
codestream and JP2 boundaries across input fragments.

The adapter maps FFmpeg's tile, precinct, codeblock and parser storage. FFmpeg
supplies reallocations, diagnostics, byte copies and `ff_combine_frame`.
Codeblock coefficient decoding, marker-segment decoding, tile reconstruction
and the encoder are outside this package.

At the November 17 checkpoint, the registered M5 decoder imported the nine
declared decoder roots and the registered parser imported `vive_j2kp_parse`.
The configured FFmpeg and FFprobe build exited 0. All 15 upstream
`fate-jpeg2000dec` reference comparisons passed, including one HT codestream.
The scheduler oracle matched 11,930 walks on M5 and the physical Xeon. The
segment oracle matched 32,000 cases under ASan and UBSan on each host.
The final M5 segment reproducer compares every allocated payload byte. The
Xeon run compared the initialized payload extent. The Xeon registered feature
and a dedicated public parser fragment sweep still require qualification.

Run the focused controls from this directory against the stock release and a
matching configured build:

```sh
python3 orders_check.py STOCK_SRC STOCK_BUILD
python3 check/segments.py STOCK_SRC STOCK_BUILD OUTPUT
```

On the Xeon used here the segment test used `--cc gcc` for its available
sanitizer runtime. To repeat the registered corpus test, build this archive,
apply `ffmpeg.patch` to FFmpeg 8.1.1 and configure with the feature and the
archive's include and library paths. Enable the JPEG 2000 parser and decoder,
image2 J2K pipe demuxer, scale filter, rawvideo encoder and framecrc muxer.
Run `make SAMPLES=/path/to/fate-samples fate-jpeg2000dec` in that build.
