# Audio time-domain statistics

The registered FFmpeg 8.1.1 `astats` filter measures S16, S32, S64, FLT and
DBL in packed or planar frames. [samples.vive](samples.vive) normalizes each
sample, tracks extrema and runs, and accumulates levels and differences.
[window.vive](window.vive) maintains the sliding noise floor, entropy bins and
bit-depth masks. [report.vive](report.vive) selects measures for each channel
and the combined signal, writes frame metadata and emits the final report.

Each channel owns a fixed [state record](state.vive) for its scalar statistics
and entropy histogram. The sample history and maximum deque use separate
allocations, so a long window on many channels obeys FFmpeg’s per-allocation limit. Slice workers update disjoint
records. [frame.vive](frame.vive) controls reset boundaries, partitioning,
metadata and ownership of the original frame. FFmpeg allocates the storage,
schedules the checked workers and supplies frame, dictionary, logging and
platform math interfaces. Floating operations use the caller's rounding mode.

From the repository root, build both registered FFmpeg binaries from the
pinned source archive and compare their observable outputs.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.astats.build stock --out /tmp/astats --archive ffmpeg.tar.gz
python3 -m avfilter.astats.build vive --out /tmp/astats --archive ffmpeg.tar.gz
python3 -m avfilter.astats.check /tmp/astats/stock/ffmpeg /tmp/astats/vive/ffmpeg --native
```

The public cases compare PCM, complete per-frame metadata and the teardown log.
They exercise integer extrema, nonfinite samples, selected measure masks,
short windows, frame resets, multiple channel layouts and empty input. The
native observer also checks shared frame buffers and all four rounding modes.
