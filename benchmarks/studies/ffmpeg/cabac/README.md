# Registered H.264 CABAC decoding

These benchmarks decode valid H.264 streams through FFmpeg 8.1.1. The upstream decoder supplies the reference pixels. Eight historical checked providers, five syntax-family controls and two public Core compiler revisions use the same registered decoder entry point.

## Run

Use Linux, GNU Make, Clang, NASM, Git and Lean 4.19.0. The preparation command reconstructs the historical sources from two commits on public `main`, builds both historical compilers, and caches the products. A source clone containing `b5df8260c` and `c6014b6e7` is sufficient. The pinned FFmpeg archive is the same one used by the other FFmpeg studies.

```sh
study=benchmarks/studies/ffmpeg/cabac
cache=/tmp/vive-ffmpeg-cabac
archive="$PWD/.research-cache/ffmpeg/n8.1.1.tar.gz"
mkdir -p "$(dirname "$archive")"
test -f "$archive" || curl -fL https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/239f2c733de417201d7ad3b3b8b0d9b63285b2b1 -o "$archive"

python3 "$study/prepare.py" --cache "$cache" --archive "$archive" --cc /usr/bin/clang --jobs 8
python3 "$study/run.py" --cache "$cache"
```

With the default cache, `./benchmarks/bench study ffmpeg-cabac-throughput` runs the same historical suite. To build one comparison, pass the same `--study` to both commands. For example, `--study packed` builds the earlier compiler and three decoder products. Use `--lake /path/to/lean-4.19.0/bin/lake` with a standalone Lean installation. The system Clang supplies the C standard headers needed by FFmpeg.

To compare unification, point the preparation command at the two built Core directories used by the native benchmark suite. Each must contain its own `.lake/build/bin/nativeC` and `runtime/`. The command relinks the existing FFmpeg decoder objects against the two newly compiled archives.

```sh
python3 "$study/prepare_unification.py" --cache "$cache" \
  --before-core /path/to/b5df8260c/core --after-core /path/to/c6014b6e7/core
python3 "$study/run.py" --cache "$cache" --study unification
```

## Timed boundaries

| Study | Registered operation | Arms and inputs |
| --- | --- | --- |
| `packed` | The original libavcodec client preloads packets, warms the decoder, then clocks complete decodes of those packets. The timed client checks frame count and sampled luma. | Stock, unpacked `7e787d09` and packed `a69ad976`, using the original compiler `e7c2ebc45`. Inputs cover repeated slice initialization, 10-bit 4:2:2 field coding, 720p High and a CAVLC control. |
| `references` | One single-thread FFmpeg process decodes a complete stream, encodes rawvideo and writes it to `/dev/null`. | Stock, `963716c3` and `ecbf4e3b`, on short references, long references and macroblock-adaptive frame/field coding (MBAFF). |
| `residual` | The same complete process interval covers residual decoding and its registration overhead. | Stock, original single-block `63b648c8`, normalized single-block `dbb2e804` and four-block `0265a797`, on progressive, 10-bit field and 720p inputs. |
| `skip` | The complete process crosses the checked skip-flag and slice-termination provider. | Stock, four-block `0265a797` and fused skip/terminate `64e5a988`, on 720p, MBAFF and CAVLC inputs. |
| `syntax` | One syntax family at a time uses its upstream implementation in the registered four-block decoder. The same process interval measures the effect. | Stock, checked four-block and five native switches for flags, motion/reference indices, coded-block patterns, prediction and macroblock types/QP. Each observer confirms exactly which syntax calls switched. |
| `unification` | The complete process links the same FFmpeg objects against the before and after archives. | Stock, Core `b5df8260c` and Core `c6014b6e7`. Both compile all 26 procedures from `64e5a988` and the same frozen stdlib. The old entry module receives its required `import storage` marker. |

The reference, residual, skip and syntax studies use the original compiler `4081eca7f`. The archived skip screen also reports experimental buffers of 8, 16 and 32 skipped macroblocks. Its retained record contains their full-film timings. The runnable skip comparison uses the committed fused procedure. The independent C++/Rust microcases cover CABAC residual, skip and reference operations at their individual procedure boundaries. [Original study pins and metrics](../../../coverage/ffmpeg-cabac.json) · [Native video cases](../../../cases/ports/ffmpeg/video)

## Qualification and diagnosis

The stock decoder emits 14,598,144 raw bytes across the eight distinct inputs. Each selected production and observation binary must reproduce its full stream byte for byte. The 720p input contains the first six complete access units of the original 48-frame stream. Its coded prefix is 95,906 bytes and decodes to 8,294,400 bytes. The other inputs preserve their complete original bitstreams. [Input pins, original sizes and expected counts](study.json)

### Fixture sources and third-party notices

All eight media inputs come from Vive's synthetic H.264 fixture generators. Their pixel planes, reference pictures and coding patterns are reproducible from the introducing sources. The baseline stream is also present at its original path in public `c6014b6e7`.

| Retained input | Generation source under `ports/ffmpeg/` | Picture or bitstream source |
| --- | --- | --- |
| `baseline` | `c1f9a4d409:h264_idct_bench.py` | `source_pixels()` produces the synthetic planes and `encoder_args()` selects the baseline libx264 profile. [Public retained stream](https://github.com/vive-code-lang/vive/blob/0d2ec4862d4a9201d8c8d13208c0890411f0cb4c/ports/ffmpeg/results/h264-idct/streams/baseline.h264) |
| `dc-8` | `c33d67b10:h264_cabac/depth_fixtures.py` | `stream()` constructs the parameter sets, anchor and predicted slices for the selected bit depth. |
| `pb1-420`, `pb2-422-field` | `06a5c401e:h264_cabac/fixtures.py` | `picture()` produces 21 synthetic pictures. `CASES` selects progressive 8-bit 4:2:0 or interlaced 10-bit 4:2:2 encoding. |
| `ref-short`, `ref-long` | `963716c37:h264_cabac/ref_fixture.py` | `stream()` constructs reference anchors and explicit short- or long-term reference-list commands. |
| `mbaff-samples-tff` | `ecbf4e3be:h264_cabac/views_fixture.py` | `create()` encodes the generated `picture('yuv420p', False)` planes with top-field-first MBAFF. |
| `720p-first6` | `c33d67b10:h264_cabac/fixtures.py` | `create()` encodes FFmpeg's procedural `testsrc2` pattern with libx264. This module retains the first six access units. |

The historical CABAC procedures and adapter headers carry `LGPL-2.1-or-later` identifiers. The registration patches retain source context from FFmpeg commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Preserve those identifiers, upstream copyrights and applicable license text when redistributing the sources or resulting FFmpeg builds. The repository carries FFmpeg's LGPL 2.1, LGPL 3 and GPL 3 texts alongside its build documentation. Original Vive contributions follow the repository license and notice. [Vive notice](../../../../NOTICE) · [Licensing guide](../../../../docs/licensing.md) · [FFmpeg license texts](../../../../docs/third-party/ffmpeg-8.1.1)

The observation executables wrap the real checked ABI and forward every argument. They record provider calls, the 16 CABAC syntax categories, and coded, skipped and slice-ending macroblocks. For a preloaded decode, subtracting a zero-repeat trace from a one-repeat trace removes the demux and warm-up calls. Process CPU covers the child’s user and system time. Preloaded wall time comes directly from the client’s inner timer. Per-syntax rates divide observed events by the corresponding decode interval.

```sh
python3 "$study/run.py" --cache "$cache" --qualify-only
python3 "$study/run.py" --cache "$cache" --study skip --case 720p-first6 --cpu 4 --rounds 3 --output /tmp/skip.json
jq '.qualifications["720p-first6"].arms.skip.process.skip_outcomes' /tmp/skip.json
jq '.studies.skip["720p-first6"].summary' /tmp/skip.json
```

Choose a CPU available to the process. The runner retains all balanced groups and records the sibling CPU’s ticks over the timed window. A round covers all six orders for three arms, four balanced orders for the residual study and fourteen for the seven-arm syntax comparison. `--target-ms` controls the stock pilot for the preloaded client, with the same repeat count across its arms. Generated C and objects are under `$cache/products/ARM/link/` for the historical providers and directly under `$cache/products/{before,after}-unification/` for the matched pair.

## Xeon qualification

On an Intel Xeon Platinum 8573C, a clean build of the two historical compilers, nine decoders and five syntax controls took 9 minutes 7.61 seconds on eight logical CPUs. It began with the portable source trees and FFmpeg archive already available. The default 14 historical comparisons took 9.68 seconds on that fresh build and 9.40 seconds on the earlier cache. Three balanced rotations across all 16 comparisons took 25.11 seconds and retained 1,086 timed invocations in 294 groups. CPU 64’s hardware sibling recorded only idle ticks during the timed window.

Packed state took 0.775× the previous decoder’s preloaded time on the DC fixture. Four-block residual decoding took 0.963× normalized single-block time on the six 720p frames and 0.941× on the 10-bit field stream. The combined run’s post/pre-unification elapsed ratios were 1.0002× on both streams. On 720p both compilers made 78,531 checked syntax calls, 7,669 four-block calls, 10,456 scalar residual calls and 18,000 fused skip calls. [Measurements and observed calls](results/xeon-8573c.json) · [Raw timed groups](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/cabac/results/xeon-8573c-groups.jsonl)
