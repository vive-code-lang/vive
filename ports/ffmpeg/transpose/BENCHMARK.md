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

## Apple M5 Max

The checked graph took 2.80–3.46× as long as stock for RGB24, 3.92–4.29× for RGBA and 4.30–5.44× for YUV420P. Across all 12 cells, the median stayed above 1 for both run orders considered separately. Each pair processed 69 frames per arm at 321×183 or five at 1280×720. The table gives median milliseconds per frame and the middle half of the 12 matched ratios.

| Format | Input pixels | Rotation | Stock ms | Vive ms | Vive/stock | Paired IQR |
|---|---|---|---:|---:|---:|---:|
| RGB24 | 321×183 | Clockwise | 0.042 | 0.120 | 2.80 | 2.71–2.99 |
| RGB24 | 321×183 | Counterclockwise | 0.044 | 0.125 | 2.82 | 2.72–2.96 |
| RGB24 | 1280×720 | Clockwise | 0.613 | 2.118 | 3.46 | 3.31–3.64 |
| RGB24 | 1280×720 | Counterclockwise | 0.645 | 2.154 | 3.41 | 3.17–3.69 |
| RGBA | 321×183 | Clockwise | 0.029 | 0.120 | 4.09 | 3.69–4.31 |
| RGBA | 321×183 | Counterclockwise | 0.027 | 0.121 | 4.29 | 4.00–4.84 |
| RGBA | 1280×720 | Clockwise | 0.511 | 2.092 | 4.21 | 3.75–4.37 |
| RGBA | 1280×720 | Counterclockwise | 0.567 | 2.198 | 3.92 | 3.36–4.81 |
| YUV420P | 321×183 | Clockwise | 0.031 | 0.136 | 4.30 | 4.10–4.46 |
| YUV420P | 321×183 | Counterclockwise | 0.029 | 0.131 | 4.52 | 4.30–4.69 |
| YUV420P | 1280×720 | Clockwise | 0.406 | 2.109 | 5.22 | 4.87–5.58 |
| YUV420P | 1280×720 | Counterclockwise | 0.406 | 2.243 | 5.44 | 5.18–5.61 |

The interval was 2026-10-26 21:21:56.821–21:22:04.759 UTC on an 18-core Apple M5 Max, macOS 26.7.1, with Apple Clang 21.0.0. Other team benchmarks paused, and the Mac remained shared and unpinned. Its one-minute load average was 17.01 before and 18.16 after the run. Source frames were resident and reused. The results measure this warm, single-threaded registered graph, including its frame handling. The time spent in the checked pixel loop alone, whole-command startup and full video transcoding were outside the scope of this comparison.

The run used FFmpeg n8.1.1 (`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`), Core `fc5d5d5307b5efda65744ae73528238c06740a34`, and the candidate's final cross-plane preflight. The source was frozen before the run and committed afterward as `536fbd2974fa9a665ce9719927873809a018ca87`. All 13 filter, benchmark and fixture files matched that commit byte for byte, and regenerating the filter produced the C used to build the timed archive. The receipt keeps the original `pending-staged-source` argument alongside the verified revision. [Complete byte comparisons](results/macos-arm64/qualification.json) · [Ordered samples](results/macos-arm64/samples.tsv) · [Build, host and paired statistics](results/macos-arm64/results.json)
