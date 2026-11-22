# FFmpeg product measurements

This guide includes retained study recipes. Run `./benchmarks/bench study` for the current maintained selectors. For an older selector, search `./benchmarks/bench coverage QUERY --details` and use the direct driver or the [frozen benchmark checkout](../../README.md#historical-performance-evidence). Historical commands and results below describe their original study boundaries.

These studies use the actual FFmpeg 8.1.1 command, public AVCodec/AVFormat client, or Vive application. The original port experiments pinned FFmpeg to `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The registry links each replay to its source and evidence. Historical products can use different Core compiler revisions. The native suite builds the matched pre-unification, post-unification, Clang C++ and Rust comparisons.

Run one prepared profile from the repository root. The command first compares outputs, then takes two samples per product in alternating order.

```sh
python3 benchmarks/studies/ffmpeg/run.py mpeg4-encode --rounds 2
python3 benchmarks/studies/ffmpeg/run.py mpeg4-encode --rounds 6 \
  --arm stock=/path/to/stock/ffmpeg --arm checked=/path/to/checked/vive-ffmpeg \
  --arm control=/path/to/independent-c/vive-ffmpeg --artifacts /tmp/vive-encode-run
```

The JSON records each invocation, work units, binary paths and sizes, host, Python-launched child peak RSS, wall time, user and system CPU time, and output size. Each job also reports median time per work unit and the median paired wall-time ratio to its named reference. Registered build receipts contribute their source revision and profile when available. `--artifacts` retains the input, outputs and report in a new directory. Use `--cpu N` on Linux for a fixed CPU. The resident QOI, VP8, Ogg and CAF clients also report time inside the codec or format API. Their process clocks include startup. The playback clock includes SDL’s real wait for presentation.

Use `--rss-control` to measure resident memory from a small native launcher after the paired clocks. It checks the complete qualification output again and records `jobs[].native_peak_rss_bytes` by product. When qualification and timing use different commands or output destinations, it measures both. The existing `max_rss_bytes` field retains the original Python `wait4` observation. On Linux the launcher can set the apparent peak of a small process. On the same 20,113-sample PCM input, holding 0, 32 or 64 MiB in Python moved the apparent stock and checked FFmpeg peaks from 16.50 to 48.75 and 80.83 MiB. Native observations were 9.75–10.50 MiB with all 40,226 output bytes equal. On M5 Max, both launchers stayed within 10.84–11.06 MiB across the three held-memory sizes. [Two-host process-memory control](../../README.md#historical-performance-evidence)


The MP3 synthesis studies run the original fixed DCT through standalone and registered decoders, and compare the original and grouped x86 float windows over eight complete stream traversals. [MP3 synthesis commands](mp3_synthesis/README.md)

The registered PCM studies cover all five original packed/planar codecs, the compiler-only lowering, and all 25 signed/unsigned, integer and IEEE codec paths. Select a short startup job or the original 16 MiB stream for any codec. [Registered PCM commands](pcm_codecs/README.md)

The AMR speech studies expose a warmed public AVCodec clock and a separate full FFmpeg process clock. The default uses 72 independently encoded NB and WB frames. Individual modes and the seven historical decoder cohorts can be replayed explicitly. [AMR speech decoding](../../../ports/ffmpeg/amr/README.md)

The registered PCM rechunk study measures aligned DAUD, split, append and fractional raw-PCM delivery. Its 80-process default and 1,600-process full profile can also compare before/after Core providers linked into the same FFmpeg objects. [PCM rechunk setup and replay](../../../ports/ffmpeg/bsf/pcm_rechunk/README.md)

## V360 projection and MPEG-4 encoding

Start with stock and registered FFmpeg 8.1.1 builds. The study decodes the FATE `crew_cif.nal` sample once with stock, outside the clocks. Both commands project the same 300 raw frames using V360 linear interpolation and encode MPEG-4 with two B pictures. Qualification compares every output byte within each CPU selection. The native job allows FFmpeg's runtime dispatch. The portable job disables FFmpeg's CPU flags, so the registered comparison and prediction workers run wherever FFmpeg would normally dispatch to assembly. Clang still selects instructions in those workers.

```sh
python3 benchmarks/studies/ffmpeg/run.py v360-mpeg4 --warmups 1 --rounds 6 \
  --input crew=/path/to/fate/samples/h264/crew_cif.nal \
  --arm stock=/path/to/stock/ffmpeg --arm checked=/path/to/registered/ffmpeg \
  --artifacts /tmp/vive-v360-mpeg4
```

An optional `--arm before=/path/to/previous/ffmpeg` adds a second registered build. Use `--job native` or `--job portable` to select one path. FFmpeg's `-benchmark` supplies internal wall and CPU time for the transcode at millisecond precision. The report records these as `operation_ns` and `operation_cpu_ns`. They include filter setup, raw input, encoding, output and flush. The separate process clocks include startup and shutdown. Filtering and encoding each use one worker. Compare times and exact outputs separately for each target and CPU selection.

## Product preparation

By default, the receiver looks under the primary clone’s ignored `.research-cache/ffmpeg` directory. Set `VIVE_FFMPEG_CACHE` or pass `--cache DIR` for another build directory. Each missing executable reports its product name and the corresponding `--arm NAME=PATH` option. Stock and registered arms use the FFmpeg CLI. Standalone checked and independent C applications use their own historical dialect. The G.711 study takes the original commands, implementation names and executable paths from the four `ports/ffmpeg/results/mac-process-*/environment.json` receipts.

| Profiles | Matching product sources |
| --- | --- |
| MPEG-4 encode, serial/parallel recode, copied PCM, horizontal flip | `ports/ffmpeg/results/encode/bench.md`, `ports/ffmpeg/authoring/encode/build_control.py` and the per-feature drivers in `ports/ffmpeg/results/recode/`. The original repaired C encoder and serial C recoder are separate arms. |
| QTRLE and MPEG-4 file-to-raw transcode | `ports/ffmpeg/authoring/transcode/bench.py` and `ports/ffmpeg/results/transcode/bench.json` identify the checked, independent C and stock binaries. |
| Registered codecs, filters and public BSFs | The build and qualification sources beside `ports/ffmpeg/upstream/`, `ports/ffmpeg/transpose/`, `ports/ffmpeg/ffv1/`, `ports/ffmpeg/mpaudio/` and `ports/ffmpeg/bsf/` specify each original package. Supply the corresponding stock and checked binaries with `--arm`. Resident clients require the original static libraries, generated headers and FFmpeg source tree beside those executables. |
| PNG and WebP applications | `ports/ffmpeg/png_file_check.py` and `ports/ffmpeg/webp/cli_check.py`. PNG compares the standalone command, registered decoder and stock command on exact known RGBA pixels. |
| Headless player | `ports/ffmpeg/play/check.py` creates the qualification data and input media. `ports/ffmpeg/play/measure.py` defines the release command and SDL settings. Keep the prepared `ffplay-workload/{stock,release,sdl,selected-tests,selected.json}` directory together. |

## Rebuild archived products from a public clone

The source inventories use public Vive commits `c6014b6e7` and `fc01098a76a8`. Staging applies the original port or compiler changes to the files listed in each inventory. The private review branches are unnecessary. FFmpeg configuration and Core compilation happen once, outside each timed replay. Linux builds use Clang, NASM and the normal FFmpeg build tools. The two FFplay profiles also require SDL 2.30.

| Product profiles | Core exporter used in qualification |
| --- | --- |
| `daud caf fieldorder vflip play-clock play-refresh` | Original `f88f5f1a8`. Reconstruct with `prepare.py compiler issuer-f88`. |
| `rawvideo ogg-flac ogg-vorbis vp8` | Public pre-unification `b5df8260c`. |
| `mpeg4-unpack cyuv` | Public post-unification `c6014b6e7`. |
| `probe-before probe-after` | Original `d0ad6bf54`. Reconstruct with `prepare.py compiler issuer-probe`. These build the two scalar-call applications for `ffprobe-scalar`. |

This example rebuilds both D-Cinema providers, fetches the official original packet and runs the public study. Use a Lean 4.19.0 toolchain on `PATH`. Each Core tree supplies its own exporter and runtime headers.

```sh
study=benchmarks/studies/ffmpeg
cache=/tmp/vive-ffmpeg-products
sources="$cache/historical/sources"
mkdir -p "$cache"
curl -fsSL https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1 \
  -o "$cache/n8.1.1.tar.gz"
python3 "$study/prepare.py" compiler issuer-f88 --sources "$sources"
python3 "$study/prepare.py" stage daud --sources "$sources"
python3 "$study/fetch_media.py" daud --cache "$cache"
core="$sources/issuer-f88/core"
python3 "$study/prepare.py" build daud --sources "$sources" --cache "$cache" \
  --archive "$cache/n8.1.1.tar.gz" --native-c "$core/.lake/build/bin/nativeC" --core-tools "$core"
./benchmarks/bench study ffmpeg-command-daud -- --cache "$cache" --sources "$sources"
```

For a public Core revision, run `lake build nativeC` inside its `core/` directory and pass that directory as `--core-tools`. The Ogg builders also require `--ffmpeg-source DIR` containing the extracted pinned FFmpeg archive and `--samples "$cache/historical/samples"`. The VP8 profile builds a single library containing the original and named checked decoder. The receiver selects each decoder explicitly and reuses the historical resident AVCodec client.

Run `fetch_media.py` with any combination of `daud mpeg4-unpack ogg-flac ogg-vorbis cyuv vp8 mp3 webp`. It fetches the external originals once. The checked-in 4,068-byte CAF contains 128 ALAC packets in 15-short/1-long periods. The 48×32 recode input contains nine original generated pictures. H.264 and QOI use project fixtures already in Git. Override individual external inputs with `--input NAME=PATH`.

The coverage registry records bounded replays under `replay` and original full experiment commands under `command` where the original invocation is recoverable. Those full commands use the conventional `.research-cache/ffmpeg` location and, where applicable, an exclusive Linux CPU 8 with its sibling 9 idle. The original Vorbis command also takes its separate prepared media directory. `original/ffprobe_scalar.py` preserves the complete two-size, three-provider timing program at `c902c0d70:ports/ffmpeg/probe/bench.py`. The bounded `ffprobe-scalar` replay uses its 64 KiB PCM input and five-field CSV projection. The `ffprobe` replay compares every returned field in complete WAVE and AIFF JSON documents.

## Retained qualification

The 39 process and resident studies in `ffmpeg-products.json` passed 76 workloads in 358 timed child processes. The seven AVBSF and indexed Matroska studies in `ffmpeg-packet-products.json` passed 23 workloads in 108 timed child processes. The macOS runs used Apple M5 Max and the Linux runs used Intel Xeon Platinum 8573C. Each record identifies the actual product, job, measured units, argument vector and CPU affinity.

[Qualification and product provenance](../../README.md#historical-performance-evidence) · [All 466 raw samples](../../README.md#historical-performance-evidence) · [AVBSF and indexed Matroska builds](packet_products/README.md)

The process-memory diagnostic and 466-sample qualification payload are archived evidence. Restore the `studies` artifact group with `python3 scripts/artifacts.py restore studies`; consult the [artifact catalog](../../../docs/artifacts/README.md) for release inventories.
