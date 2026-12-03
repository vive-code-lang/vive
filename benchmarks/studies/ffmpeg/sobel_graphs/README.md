# Measure Sobel filtering in a loaded FFmpeg graph

Use `ffmpeg-sobel-fma-graph-clock` to compare five implementations of the same filter on a loaded 1920×1080 gray frame. The FFmpeg 8.1.1 graph connects `buffer → sobel → buffersink` with one worker, scale 0.875, delta −0.5 and automatic x86 dispatch. Each client must produce the entire 2,073,600-byte stock output before timing begins. [Frame and expected output](../sobel_frames/NOTICE.md) · [Other FFmpeg studies](../README.md)

The maintained selector supplies `fma --shipping` to the driver. It compares FFmpeg's own Sobel implementation (`stock`) with the same checked application compiled by two frozen Core revisions (`before` at `b5df8260` and `after` at `c6014b6e`) and callbacks written in C++ and Rust. The C++ and Rust callbacks use five companion exports from the `before` build. [Study selection](../../../suite.toml) · [C++ callback](../../core/checked_lanes/fixtures/sobel.cpp) · [Rust callback](../../core/checked_lanes/fixtures/sobel.rs)

## Run

Use Linux x86-64 with AVX-512 ICL and FMA, Clang and Clang++ 18, Rust, GNU make, SDL2, zlib, NASM and Lean 4.19.0. The first run prepares the frozen compilers from Vive Git history and builds a static SDK from pinned FFmpeg source. Pass `--ffmpeg-archive FILE` for an offline SDK build or `--stock-sdk DIR` for a matching configured build. Run both commands from the repository root to reuse the same products. [Build driver](products.py)

```sh
work=$(mktemp -d)
./benchmarks/bench study ffmpeg-sobel-fma-graph-clock -- \
  --cache "$work/cache" --check-only --artifacts "$work/pixels" --out "$work/check.json"
./benchmarks/bench study ffmpeg-sobel-fma-graph-clock -- \
  --cache "$work/cache" --full --out "$work/clock.json"
```

The first command retains the output frames and their qualification records. The second also checks the pixels, then times the filter after three warm frames. By default the quick schedule measures two frames per process in one block of rotated arm orders. `--full` measures sixteen frames in each process and uses two blocks, with 50 accepted children in total. Set `--cpu N` to choose a Linux CPU. A block qualifies when every child's inner CPU time is at least 99% of its wall time and its SMT sibling stays idle. If the schedule finishes short, the driver writes the observations, then exits unsuccessfully. Inspect `planned_blocks` and `summary.accepted_blocks`. [Schedule and acceptance logic](run.py)

In `$work/clock.json`, `summary.clocks.wall_ns` and `summary.clocks.cpu_ns` summarize the resident graph's measured frames. `arm_median` holds the absolute elapsed times. `median_of_block_ratios` divides within-block arm medians before taking the median across accepted blocks. The separate `outer_wall_ns` and `outer_cpu_ns` fields in the child observations cover the process lifetime.

## Shipping comparison

The recorded five-arm comparison used two seeded cohorts of 50 accepted children each. The table reports the median wall time for sixteen loaded frames in each cohort. [Original study guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/ffmpeg/sobel_graphs/README.md#shipping-comparison)

| 16 loaded HD frames | First wall median | Second wall median |
| --- | ---: | ---: |
| Stock FFmpeg | 22.237 ms | 22.299 ms |
| Clang++ 18.1.3 | 45.558 ms | 45.700 ms |
| Rust 1.75.0 | 88.196 ms | 88.306 ms |
| Vive b5 | 171.630 ms | 173.395 ms |
| Vive c601 | 172.066 ms | 173.270 ms |

Both seeded 50-child cohorts passed physical admission. The paired c601/stock ratios were 7.790 and 7.757, c601/C++ was 3.789 and 3.796, c601/Rust was 1.962 and 1.961, and c601/b5 was 1.008 and 0.999. The checked stencil investigation isolates the packed gradient and sink lowering in the row. These clocks measure its cost across the complete registered graph. [Checked Sobel packed-stencil issue](https://github.com/vive-code-lang/vive/issues/284)


## Original comparisons

The earlier studies varied the square-root implementation (`sqrt`), row implementation (`multiview`) or compiler revision (`fma`) separately. Their FMA schedule included a second invocation of the identical held program to estimate variation. To recompute those results from saved child observations, invoke the direct driver from the repository root. Substitute `sqrt` or `multiview` for `fma` to select a different comparison.

```sh
python3 benchmarks/studies/ffmpeg/sobel_graphs/run.py fma --history
```

Omit `--history` to prepare and run the historical clients on the host described above. The FMA clients use issuers `f916623e`, `ca489a5e` and `683fe726`. The square-root clients use `8d6856fa` and `1667da9e`. The archived comparison documents the exact schedules, arm definitions, admission counts and source-built ratios. [Historical comparison](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/ffmpeg/sobel_graphs/README.md#original-comparisons) · [Original observations](original.json.gz) · [Recorded source-built observations](qualification.json.gz)
