# Cost of module-private procedure lookup

The change lets independent Core modules each declare a private procedure named `raw_input`. A shared source spelling previously made the FFmpeg transcode and MPEG-4 encode modules impossible to import together. The measurements below time the actual macOS arm64 `vive check` and `nativeC export` command-line tools.

## First scoped resolver

Against `96ea31c750120416e6613cf03032dc5e7f2fca1e`, the first resolver added **0.049–0.105 ms of paired median child CPU time** to checking the three real applications. The paired child-CPU ratios for their native exports were 0.972–0.987. On the balanced 1,024-procedure case it took **6.30 ms more CPU** and **5.97 ms more elapsed time**. All 20 corresponding CPU measurements were higher than baseline at both 512 and 1,024 procedures.

| Accepted command | Procedures | Baseline ms | First scoped ms | Paired wall ratio [P25, P75] | Paired CPU ratio [P25, P75] | Paired CPU Δ ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Transcode check | 46 | 12.557 | 11.976 | 0.980 [0.944, 1.022] | 1.009 [0.996, 1.020] | +0.056 |
| Transcode export | 46 | 15.095 | 14.389 | 0.973 [0.947, 0.999] | 0.984 [0.969, 1.004] | −0.111 |
| MPEG-4 encode check | 49 | 14.476 | 12.859 | 0.974 [0.927, 1.009] | 1.017 [0.985, 1.029] | +0.105 |
| MPEG-4 encode export | 49 | 14.898 | 14.450 | 0.939 [0.893, 0.993] | 0.972 [0.951, 1.001] | −0.225 |
| Owned collections check | 72 | 18.514 | 18.743 | 0.981 [0.965, 1.035] | 1.004 [0.994, 1.025] | +0.049 |
| Owned collections export | 72 | 20.231 | 19.764 | 0.970 [0.951, 1.007] | 0.987 [0.971, 1.006] | −0.167 |
| Balanced tree check | 128 | 13.347 | 12.527 | 0.982 [0.941, 1.024] | 1.007 [0.997, 1.023] | +0.056 |
| Balanced tree check | 512 | 22.652 | 24.010 | 1.046 [1.015, 1.105] | 1.109 [1.089, 1.117] | +1.641 |
| Balanced tree check | 1,024 | 39.945 | 45.934 | 1.151 [1.126, 1.181] | 1.190 [1.170, 1.216] | +6.298 |

Times are medians of 20 fresh processes per cell. Each ratio uses matched observations from the same round. The real source files are the unchanged FFmpeg transcode and encoder drivers and the collection conformance program importing the owned hash set, hash map and deque. All matched checker outputs and generated C were byte-identical. The three real C exports were 22,921, 24,584 and 15,653 bytes. [Exact commands and full statistics](v1.json) · [480 raw observations](v1.tsv)

### Startup and joined input

A single trivial accepted procedure took 10.507 ms to check and 11.597 ms to export with the baseline, versus 10.306 and 10.657 ms with the first resolver. Across both compilers this fixed-process-plus-minimal-work reference accounts for roughly **54–86%** of the corresponding real wall medians. It includes process startup, loading a file, checking one procedure and, for an export, generating a tiny C wrapper. This explains why small wall-clock changes are hard to attribute to name lookup. The TSV separately records the child’s user and system CPU.

The baseline rejected both joined commands because the two modules declared `raw_input`. The first resolver checked 96 typed procedures in a median 14.526 ms and exported 48,014 bytes of C in 17.652 ms. The native export grants host trust to both foreign modules. These are independent candidate latencies. [Joined source](joined.vive)

### Source and method

The baseline compiler was built from the pinned `96ea31c` release. The candidate was built from that archive with only `core/Vive/Values/Syntax.lean` and `Check.lean` changed in the compiler source tree. Both files are byte-identical to those published in `fd81f5b02fef3a5db15748f1612365a416aa9b8a`. The first resolver searches the full procedure list for each private declaration to discover cross-module spelling collisions. The synthetic source uses 127, 511 or 1,023 distinct private names and one public procedure. Its complete binary call tree keeps each node reachable, with no spelling collisions. Parsing, the existing structural checks, and call lookup also contribute to its whole-check times.

The run used Lean 4.19.0 on Apple M5 Max with macOS 26.7.1. Both programs read the same absolute source paths. Before timing, the harness verifies output equality on previously accepted files and the precise joined-input diagnostic on the baseline. It warms every eligible arm, balances ten AB and ten BA orders per accepted case and shuffles case order within each round. The joined case is run only on eligible compilers. All 480 timed commands completed on the first run, from 14:57:11.166 to 14:57:20.264 UTC on 2026-10-26 including warmup. CPU placement remained under the macOS scheduler. [Benchmark harness](bench.py)

To reproduce the first comparison, put the baseline tools in the `--baseline` directory, build the candidate tools with `lake build vive nativeC` inside its `core/`, and place the supplied joined fixture in `$STAGE/fixture/joined.vive`. Keep both driver sources and the `core/std/` and `core/bench/owned-collections/` contents from the same baseline. From the repository root run:

```sh
python3 ports/ffmpeg/results/compiler/private-procs/bench.py \
  --baseline "$BASELINE/core/.lake/build/bin" --stage "$STAGE" \
  --scratch /tmp/vive-private-proc-inputs --measure /tmp/private-procs-v1.json
```
