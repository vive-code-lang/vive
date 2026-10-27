# Registered transpose on Linux x86-64

The maintained checked filter ran faster than stock in all six 321×183 cases and both 1280×720 RGB24 cases on this Xeon. At 1280×720, it took 1.21–1.22× stock time for RGBA and 1.45–1.53× for YUV420P. The builds retained FFmpeg's x86 dispatch. In separate untimed FFmpeg commands and graph clients, GDB observed the stock SSE2 8×8 routine for YUV420P, stock's generic routines for RGB24 and RGBA, and `vive_transpose_slice` in every Vive case. The experiment measures those selected workers with the graph overhead. It has no forced-scalar stock comparison. [Dispatch and input verification](verification.json)

| Format | Geometry | Rotation | Stock ms/frame | Vive ms/frame | Paired Vive/stock | Paired IQR |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| RGB24 | 321×183 | Clockwise | 0.0545 | 0.0427 | 0.770 | 0.748–0.784 |
| RGB24 | 321×183 | Counterclockwise | 0.0545 | 0.0435 | 0.793 | 0.788–0.803 |
| RGB24 | 1280×720 | Clockwise | 0.8292 | 0.7367 | 0.886 | 0.879–0.890 |
| RGB24 | 1280×720 | Counterclockwise | 0.8258 | 0.7875 | 0.951 | 0.935–0.969 |
| RGBA | 321×183 | Clockwise | 0.0331 | 0.0315 | 0.948 | 0.888–0.957 |
| RGBA | 321×183 | Counterclockwise | 0.0330 | 0.0319 | 0.967 | 0.951–0.995 |
| RGBA | 1280×720 | Clockwise | 0.6292 | 0.7668 | 1.212 | 1.202–1.260 |
| RGBA | 1280×720 | Counterclockwise | 0.6347 | 0.7712 | 1.221 | 1.207–1.255 |
| YUV420P | 321×183 | Clockwise | 0.0365 | 0.0246 | 0.666 | 0.651–0.690 |
| YUV420P | 321×183 | Counterclockwise | 0.0370 | 0.0252 | 0.686 | 0.670–0.709 |
| YUV420P | 1280×720 | Clockwise | 0.2601 | 0.3760 | 1.448 | 1.410–1.466 |
| YUV420P | 1280×720 | Counterclockwise | 0.2616 | 0.3967 | 1.527 | 1.516–1.567 |

## What ran

FFmpeg n8.1.1 `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` used Ubuntu Clang 18.1.3, NASM 2.16.01, and the same restricted FFmpeg configure profile on both arms. The stock build used the original FFmpeg source. The Vive build used the registered filter at `1162154bc891b13998faf14e6df19abe87513bf7`, Core `fc5d5d5307b5efda65744ae73528238c06740a34` and the matching runtime. Lean 4.19.0 and its bundled Clang 15.0.1 built `nativeC`. Clang 18 built FFmpeg and the exported checked code. [Recorded version banners, flags and link commands](results.json)

The run took place on one Intel Xeon Platinum 8573C with 48 physical cores and 96 hardware threads, on Linux 6.2.0-1019-azure. The driver and all observed children used logical CPU 68, physical core 34, socket 0. The team held its sibling, CPU 69, unused. CPU frequency controls were unavailable. One-minute load averages were 19.04 before and 18.95 after. The measurement phase ran on October 26, 2026 from 22:30:41.559673 to 22:30:48.033902 UTC. The observer recorded process launch and completion, arguments, status and streams around the children. The reported nanoseconds come from `CLOCK_MONOTONIC` inside the unchanged C graph runner. Observer I/O occurred between calls and outside those clock intervals. [Child records](children.tsv)

Each case has 12 adjacent pairs with six placements in each order. Each child builds one graph thread, validates two complete frames beforehand, submits alternating resident frames, pulls and releases the filtered outputs and checks two more frames afterward. The timer includes filtering, output allocation and frame handling. It excludes program startup and graph setup. Twenty-four admission calls produced 33,332,672 visible bytes per arm, compared in full across arms. All 321 captured children returned zero. For every timed child its stdout integer agrees with the corresponding TSV row. The medians and inclusive quartiles in the table were independently recomputed from those 288 rows. This shared-host result measures the stated graph, hardware and frame shapes. [Ordered timings](samples.tsv) · [Full byte admissions](qualification.json) · [Benchmark code](../../bench.py)

## Build and correctness

The first clean build at `1162154b` reached the linker without creating `libavfilter.a`. The harness had asked Make to treat that archive as already updated. The Linux run preserved the failure, explicitly built the missing archive, and retried the unchanged script to produce the binaries timed above. Both stock and checked binaries passed 76 paired registered graph and command cases per path and both unmodified upstream FATE targets. The checked binary also passed 32 wide-pixel cases on each of the two paths. In ordinary and ASan/UBSan modes the direct client passed 18,816 oracle cases and 15 atomic refusal checks. Three injected worker failures produced zero bytes. The two 12-/16-byte isolated stock probes exited with SIGSEGV before producing data. The qualifier also compared the timed graph's executable `.text` to the real graph clients inspected under GDB. [Preflight, coverage and limitations](verification.json)

The later builder at `95444d13dde7664095b184e12cce4cd8a1ca9e0c` made `libvive_transpose.a` a prerequisite of the tools and upstream filter-format test. It built in an empty directory on its first attempt and passed the same registered, FATE and safety checks. In the 40-file source package, all code and build inputs matched that commit and one README differed by a link. The compiler and runtime remained pinned to `fc5d5d53`.

Both clean-build graph executables matched their respective timed executables byte for byte. The release `ffmpeg`, `ffmpeg_g` and `ffprobe` had identical executable code sections across builds. Their complete files and six FFmpeg library archives contained different build paths. All 288 timings come from the original `1162154b` run. [Clean-build comparisons](clean-build.json)

## Replay

Build the pinned stock and checked tools using the [filter instructions](../../README.md) and a matching Core compiler and runtime. With CPU 68 and its physical sibling available, the equivalent measurement command is below. Select a free physical core and record its topology when running on a different host.

```sh
python3 ports/ffmpeg/transpose/bench.py --measure \
  --stock "$STOCK_BUILD" --candidate "$VIVE_BUILD" --out "$FRESH_RESULTS" \
  --blocks 12 --pixels-per-sample 4000000 --seed 23908 --cpu 68 \
  --vive-revision 1162154bc891b13998faf14e6df19abe87513bf7 \
  --compiler-revision fc5d5d5307b5efda65744ae73528238c06740a34
```

`samples.tsv`, `results.json` and `qualification.json` are the original captures. `children.tsv` records all 321 child invocations, including their arguments, status, observed CPU mask and enclosing timestamps. All 288 timed children and all 24 admission children had separate stdout and stderr captures. Two Clang helper processes inherited the driver's stdout. The final `uname` sent stderr to `/dev/null`. Those three lengths are blank in the table. The timestamps enclose the child process, while the elapsed nanoseconds describe the inner graph loop. The [Apple M5 results](../../experiments/tiles/README.md) cover the same benchmark workloads on a separate host.
