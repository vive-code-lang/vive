# Registered HD Sobel graph clocks

Each command runs the original FFmpeg 8.1.1 `buffer → sobel → buffersink` graph on a loaded 1920×1080 gray frame. The graph has one worker, scale 0.875, delta −0.5 and automatic x86 dispatch. The resident warms three frames, then records process CPU time and monotonic wall time for the measured frames. Each selected resident must first write an entire 2,073,600-byte frame that matches the independently retained stock output. [Original frame and oracle](../sobel_frames/NOTICE.md)

## Run

```sh
./benchmarks/bench study ffmpeg-sobel-sqrt-graph-clock -- --cache /tmp/vive-sobel
./benchmarks/bench study ffmpeg-sobel-multiview-graph-clock -- --cache /tmp/vive-sobel
./benchmarks/bench study ffmpeg-sobel-fma-graph-clock -- --cache /tmp/vive-sobel
```

Use Linux x86-64 with AVX-512 ICL and FMA, Clang 18, GNU make, SDL2, zlib and Lean 4.19.0. The default builds a full static FFmpeg 8.1.1 SDK from the pinned upstream source. Use `--ffmpeg-archive FILE` for an offline build or `--stock-sdk DIR` to reuse the same configured build. `--repo DIR` selects a public Vive Git store. `--issuer SOURCE=CORE` reuses a prepared compiler. The three historical sources for the later FMA clock use the short names `f916623e`, `ca489a5e` and `683fe726`. The square-root issuers use the complete public `8d6856fa` and `1667da9e` revisions. [Source and issuer preparation](products.py)

The ordinary selection measures two HD frames per process. One complete rotation took 1.990 seconds for square root, 0.820 seconds for the multiview experiment and 0.835 seconds for the FMA experiment on a prepared Xeon Platinum 8573C. `--full` measures 16 frames per process in the original order schedule. `--check-only` verifies complete pixels, `--stage-only` restores sources, and `--history` recomputes the archived counts and ratios. Use `--cpu N` to pin the resident, `--artifacts DIR` to keep its complete wires and `--out FILE` to save every child measurement.

## Original comparisons

| Registered treatment | Original wall ratio | Source-built wall ratio |
| --- | ---: | ---: |
| Typed square root / foreign square-root callback | 0.17036 | 0.16958 |
| Typed square root / stock FFmpeg | 11.23043 | 11.22329 |
| Scalar interior with a row preflight / fixed checked FMA | 0.78654 | 0.79083 |
| Explicit AVX-512 interior / fixed checked FMA | 0.09463 | 0.09484 |
| Explicit AVX-512 interior / stock FFmpeg | 0.78159 | 0.78171 |
| FMA candidate `683fe726` / held `ca489a5e` | 0.90702 | 0.90872 |
| FMA candidate `683fe726` / reference `f916623e` | 0.77662 | 0.77962 |

The square-root experiment used all six orders three times. The archived tape admitted 14 of 18 triplets and the fresh tape admitted all 18. The multiview experiment used all 24 permutations. The archived tape admitted 21 quartets and the fresh tape admitted 23. Its scalar and wide controls also passed the original 34,560-call floating-point and partial-output grader. Both use the fixed checked FMA object for the fallback.

The FMA experiment measures the reference, held, candidate and a second invocation of the identical held program. Its predeclared seed schedules two repetitions of each ordering and rotates every arm through all four positions in each closed block. The primary statistic is the median of twelve ratios of within-block arm medians. The archived ten appointments recorded 1,952 children over 122 attempts, with 192 children admitted. The fresh run admitted 192 of 208. The held/null median wall ratio was 0.99909 in the archive and 0.99982 in the fresh run. Both runs require at least 99% inner CPU/wall and a quiet SMT sibling for every admitted child. The original appointment records include their whole-host affinity surveys. The fresh records retain the observed physical pair and per-child sibling counters. [Original child observations](original.json.gz) · [Source-built clocks](qualification.json.gz)

A second source-built run retained the entire child lifetime as well as the inner graph clocks. All 508 children passed admission, including 54 in the full square-root schedule, 96 in the multiview schedule and 192 in the FMA schedule. Its `outer_wall_ns` spans process launch through exit and `outer_cpu_ns` comes from Linux `wait4`. The application comparisons above use the resident’s inner CPU and wall clocks.

The port inputs came from `c8429136e`, `0b1af8c1e`, `d560d5018` and `e5b898cb`. The public source preparation reproduced all 19 checked, registration, resident and manual-control file comparisons. The new programs link one held full SDK with the original registered filter member. The stock SDK has the original 438-member libavfilter archive and 77,368-byte stock `vf_convolution.o` extent. All four checked registration object forms were independently reissued byte for byte. The archived and fresh square-root residents have different GNU build IDs, which are recorded alongside the measurements.

## Shipping comparison

```sh
./benchmarks/bench study ffmpeg-sobel-fma-graph-clock -- --shipping --full \
  --cache /tmp/vive-sobel --cpu 88 --out /tmp/sobel-shipping.json
```

The shipping comparison registers five implementations in the same FFmpeg graph. The stock arm uses FFmpeg's native Sobel. The frozen Vive arms compile the historical checked application source at b5 and c601. The C++ and Rust arms implement the registered ICL/FMA callback directly and use the b5 provider's five companion exports. Every arm matched the entire original stock HD frame. [C++ callback](../../core/checked_lanes/fixtures/sobel.cpp) · [Rust callback](../../core/checked_lanes/fixtures/sobel.rs)

| 16 loaded HD frames | First wall median | Second wall median |
| --- | ---: | ---: |
| Stock FFmpeg | 22.237 ms | 22.299 ms |
| Clang++ 18.1.3 | 45.558 ms | 45.700 ms |
| Rust 1.75.0 | 88.196 ms | 88.306 ms |
| Vive b5 | 171.630 ms | 173.395 ms |
| Vive c601 | 172.066 ms | 173.270 ms |

Both seeded 50-child cohorts passed physical admission. The paired c601/stock ratios were 7.790 and 7.757, c601/C++ was 3.789 and 3.796, c601/Rust was 1.962 and 1.961, and c601/b5 was 1.008 and 0.999. The checked stencil investigation isolates the packed gradient and sink lowering in the row. These clocks measure its cost across the complete registered graph. [Checked Sobel packed-stencil issue](https://github.com/vive-code-lang/vive/issues/284)
