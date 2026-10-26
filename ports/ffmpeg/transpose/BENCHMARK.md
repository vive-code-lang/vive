# Registered transpose benchmark

The C caller links once against each FFmpeg 8.1.1 build. Both callers run `buffer → transpose → buffersink`, with one graph thread and automatic format conversion disabled. The two sizes are 321×183 and 1280×720, both rotated clockwise and counterclockwise in RGB24, RGBA and YUV420P. The smaller size exercises uneven chroma plane dimensions and tile tails.

```sh
python3 ports/ffmpeg/transpose/bench.py \
  --stock "$STOCK_BUILD" --candidate "$VIVE_BUILD" --out "$CHECKS"

python3 ports/ffmpeg/transpose/bench.py --measure \
  --stock "$STOCK_BUILD" --candidate "$VIVE_BUILD" --out "$FRESH_RESULTS" \
  --vive-revision "$VIVE_REVISION" --compiler-revision "$COMPILER_REVISION"
```

The first invocation performs only admission. For each case, each executable feeds two different packed or planar input frames, checks every output pixel against the source coordinates and verifies the output format, swapped dimensions, sample aspect ratio, timestamps and duration. The Python driver compares the complete visible output bytes between executables. Build options must match apart from the requested feature, version permission and include/library search paths.

The measured invocation repeats admission, then runs 12 paired blocks per case. Case order is shuffled in each block. Each case puts stock first six times and Vive first six times. One process per sample builds and warms its graph and keeps two input frames resident. `CLOCK_MONOTONIC` measures feeding each frame by reference, pulling the filtered frame from the sink, and releasing that output. FFmpeg’s output allocation/pool, its frame-property copying and filter dispatch are inside the interval. Process startup, graph construction, input generation, and full-frame comparisons before and after the interval are outside it.

`samples.tsv` records the global sequence number, pair, arm order, format, dimensions, direction, completed frames and elapsed nanoseconds. `results.json` records the host, UTC interval, toolchain/build flags, source identities, and median per-arm milliseconds per frame. Its ratio is the candidate divided by stock in each matched block, summarized with the median and inclusive interquartile range. Each process is single-threaded at the graph level. Linux `--cpu N` pins the driver and its children to one logical CPU; the default macOS run has no hardware affinity.
