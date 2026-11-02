# Resident FFmpeg transpose graphs

The six entries replay the measured region in FFmpeg 8.1.1’s registered transpose filter. The original C client builds a single-threaded buffer → transpose → buffersink graph, keeps two distinct source frames resident and alternates them. The clock includes sending a frame with `KEEP_REF`, obtaining its rotated output and releasing the output. Before and after the clock, the client checks the coordinates of every pixel, plane, format, dimensions, sample aspect ratio, PTS and duration. Admission also compares the complete visible bytes across roles. [Original client and two-arm schedule](../../../../ports/ffmpeg/transpose/BENCHMARK.md)

| Study suffix after `ffmpeg-transpose-` | Original comparison | Full jobs per seed |
| --- | --- | ---: |
| `resident-initial` | Stock and initial checked scalar worker, originally measured on M5 | 288 |
| `resident-maintained` | Stock and maintained checked tile worker, originally measured on Xeon | 288 |
| `resident-dispatch` | Stock, initial, row dispatch and packed tiles on M5 | 576 |
| `tiles-maintained` | Stock, packed and four checked input/output-window choices on M5 | 1,152 |
| `tiles-residual-overlap` | Stock, packed, compact, macro, strip and window on M5 while ordered vector edits run | 1,152 |
| `tiles-residual-quiet` | The same six linked graph programs run without the vector-edit workload | 1,152 |

The first three use RGB24, RGBA and YUV420P at 321×183 and 1280×720 in both directions. The six-arm programs also allocate 1280×720 RGBA frames with 16 or 32 extra pixels of input pitch. Admission checks both pitches and requires padded and unpadded stock to produce identical visible bytes. A full pass processes 69 odd-sized or five 720p frames per timed child. The four- and six-arm schedules reuse the original balanced orders. [Four-arm dispatch](../../../../ports/ffmpeg/transpose/experiments/dispatch/README.md) · [Six-arm tiles, window choices and pitch controls](../../../../ports/ffmpeg/transpose/experiments/tiles/README.md)

The concurrent study replays the recorded sequence of Rust, preceding checked and direct checked `ordered_edits 65536 0 128` children. Each builds two-owner records, performs ordered removal and reinsertion, releases the records and verifies the original lifecycle digest. The replay reports the actual overlap with the graph process window. The recorded M5 run overlapped 36 such children. Their placement on individual cores was unobserved. The separately registered `ffmpeg-command-transpose` includes process startup and rawvideo I/O. The four `transpose-*` native cases time a standalone strip procedure. [Original concurrent intervals](../../../../ports/ffmpeg/transpose/experiments/tiles/macos-arm64/coexistence.json)

## Build and run

The builder stages the public Git source revisions for the FFmpeg adapter, initial and maintained workers, all tile patches, both original Core issuers and the ordered-edit controls. It builds the two FFmpeg configurations from the pinned n8.1.1 source package, reissues each checked worker, checks the registered object’s imports and records the actual provider in the linked client. It requires Lean 4.19.0, Clang, Rust, a C toolchain, make, patch and the FFmpeg source archive. Linux x86-64 builds also use NASM. When the package is absent, the builder downloads it by the pinned FFmpeg Git revision. [FFmpeg source and configuration](../../../../ports/ffmpeg/transpose/build.py)

```sh
python3 benchmarks/studies/ffmpeg/transpose_graph/prepare.py \
  --ffmpeg-archive /path/to/n8.1.1.tar.gz
./benchmarks/bench study ffmpeg-transpose-resident-maintained
./benchmarks/bench study ffmpeg-transpose-tiles-residual-overlap -- \
  --full --seed 23908 --output /tmp/transpose-overlap.json
```

Each full M5 and Xeon seed ran 4,608 graph children across the six original cohorts. All 84 per-profile frame pairs matched across hosts. On Linux the graph ran on CPU94, and the intentional vector competitor ran on CPU90. The Linux receipt preserves the observed CPU95 sibling activity for every full cohort. Its separately labeled provisional overlap used Rust’s default panic strategy. Both primary Xeon overlap rotations use the original Rust panic-abort and Clang observation flags. [M5 per-cell paired medians](qualification-m5.json) · [Xeon per-cell paired medians](qualification-linux.json)

The default runs three original geometries, four timed frames per child and two blocks. `--full` restores all 12 or 16 shapes, 12 matched blocks and the original frame counts. Use `--witnesses DIR` to retain the two verified output frames for each shape, `--cpu N` for a Linux graph process and `--competitor-cpu N` for its independent vector-edit process. To use a different product directory, pass `--products DIR` to both commands or set `VIVE_TRANSPOSE_GRAPHS` for the study.

The maintained M5 replay uses the retained six-arm client with zero extra input pixels. That client prints the observed pitches outside its timer. The Xeon maintained release uses the original unpadded client. The preceding and direct vector sources use the same public Core issuer at `941042fba`. The independent vector-edit study supplies the original direct removal procedure and its two workload-line changes. [Shared three-arm source builder](../../stdlib/vector_direct_edits/prepare.py) These original Vive sources carry the repository’s Apache-2.0 WITH LLVM-exception license. FFmpeg retains its own licensing terms. [Original checked vector caller](https://github.com/vive-code-lang/vive/blob/941042fba85e33f7236c38ab817157e5b30e6892/core/bench/vector-shifts/ordered_edits.vive)
