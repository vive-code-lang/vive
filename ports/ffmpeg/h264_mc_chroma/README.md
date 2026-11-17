# H.264 chroma motion compensation

FFmpeg's shared chroma DSP installs six Surface callbacks for fractional motion
compensation. Each puts or averages a block of width 2, 4 or 8 at an eighth-pixel
position. The common `ff_h264chroma_init` entry chooses byte or native-endian
16-bit storage. H.264, CAVS, RealVideo 3, VC-1, VP6 and MPEG-video low-resolution
decoding use the same callback table. H.264 luma and 4:4:4 chroma use the
separate quarter-pixel path. [Checked source](chroma.vive) · [DSP registration](register.patch) · [Pinned FFmpeg reference](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264chroma_template.c)

The checked procedure admits the complete source and output rectangles before writing. Fractional horizontal motion needs one additional source column. Fractional vertical motion needs one additional source row. The calculation supports either sign of stride. Each predicted sample rounds the bilinear sum once, and an average callback rounds again when blending with the prior destination. For integer motion between disjoint regions, a packed row can copy or average several samples per word. Intersecting physical rectangles, including two fields in one picture allocation, use a single mutable view and retain the pinned portable callback's pixel order. The adapter trusts FFmpeg's allocation, pointer and stride guarantees. All interpolation and averaging run in ordinary Vive. [Host interface](h264_mc_chroma.h) · [Adapter](h264_mc_chroma_adapter.h)

## Shared decoder checks

The M5 test compared 174,883,561 decoded bytes across fifteen FATE runs. It
observed 2,559,131 checked calls from the six decoder families above, including
nine-row VP6 passes, shared VC-1 picture storage and all three MPEG-2 lowres
settings. The selected VP5 stream also matched stock and made zero chroma calls.

The direct ASan/UBSan check compares FFmpeg's scalar callbacks at every depth
from 8 through 16, both stride directions and all 64 phases. It passed 124,416
disjoint cases, 41,472 overlapping cases and 1,536 opposite-endian 16-bit
blocks. [Callback oracle](guard.c) · [Shared-consumer replay](check.py)

## Historical H.264-only measurements

On macOS arm64 and Linux x86-64, the stock, checked and instrumented decoders produced the same 27,070,464 frame bytes across 530 frames in 28 elementary streams. Every raw output also matched between hosts. The 140,800 instrumented calls include stream discovery and final decoding. Logical call records matched between hosts. Their physical strides sometimes differ because FFmpeg chooses different frame alignments. [Arm64 results](arm64.json) · [x86-64 results](x86_64.json)

- Twenty existing streams cover Baseline, High, high-bit-depth, frame/field, lossless and 4:4:4 cases. Three 4:4:4 streams correctly make zero calls to this table. [Reconstruction inputs](../h264_pred_streams/README.md)
- Six generated streams have two PCM reference pictures and a bidirectionally predicted picture per group. For each tested 4:2:0 depth all 384 width, operation and phase combinations executed. The 10-bit 4:2:2 case covered every reachable phase in this stream, with even vertical eighths. The producer independently checked 933,888 decoded anchor samples and 75,264 predicted chroma samples from the original anchors. The trace observed both reference lists, 10,080 calls using a long-term reference and 29,576 edge-emulated calls. [Bitstream producer and pixel oracle](fixtures.py)
- Two complementary-field streams predict a bottom field from the already decoded top field of the same picture. The producer checked all 21,504 field-picture samples. Of 96 calls referencing the current picture, 72 took the overlapping-view path. Both hosts reproduced the same numbers. [Trace probe](capture.c)

The sanitizer harness exercised the actual three widths and both operations against FFmpeg's portable callbacks across five depths and all 64 phase positions. It compared 57,600 tightly bounded disjoint cases and 23,040 shared-buffer cases with positive and negative strides. It also tested every 8-bit input pair in each of eight packed-average lanes, 14 no-write refusals, empty null views and an unaligned high-depth input. The full guard, original C oracle and checked exports ran under ASan/UBSan with Apple Clang 21 and Linux GCC 13.3. [Direct tests](guard.c) · [Decoder replay driver](check.py)

## Historical H.264 decoder timings

The x86-64 comparison measured decoding preloaded packets through final frame drain. `stock` uses normal FFmpeg CPU dispatch. `previous` is the first scalar checked implementation of these same callbacks. `vive` is the selected checked implementation. Only disjoint integer-phase motion differs between the latter two. On the Baseline, High and High10 streams, integer motion represents 92–93% of calls. All three arms used Clang 18.1.3 and the same stock dependencies on a Xeon Platinum 8573C. The harness pinned CPU 42 and its sibling 43 was idle for 99.89% of measured host ticks. Each of the six possible arm orders occurred twice per stream. The ratios below are medians of matched elapsed times. [288 measurements, interquartile ranges and calibration](timings.json) · [Harness](bench.py)

| Stream | Selected / stock | Selected / first checked |
| --- | ---: | ---: |
| Baseline 8-bit | 1.139 | 0.779 |
| High 8-bit | 1.170 | 0.757 |
| High 10 | 1.111 | 0.826 |
| 10-bit 4:2:2 field | 1.311 | 0.803 |
| All phases, 8-bit 4:2:0 | 1.582 | 0.985 |
| All phases, 14-bit 4:2:0 | 1.240 | 0.977 |
| Complementary fields, 8-bit 4:2:0 | 1.411 | 1.000 |
| Complementary fields, 10-bit 4:2:2 | 1.439 | 0.996 |

## Reproduce

Both hosts used C generated by Core `188ec40946f4e6b2810e66eab5af884b1ef7efb6` and that revision's runtime headers. The selected C translation units are 17,262 bytes for disjoint regions and 10,516 bytes for a shared region. Compared with the scalar control, the shared-region unit is byte-identical. The release used Apple Clang 21.0.0 or Ubuntu Clang 18.1.3 at `-O3 -fPIC`. The registration unit imports the two checked symbols. The release includes no tracing. [Object and header provenance](provenance.json)

From the repository root, set `CORE` to the built Core tree and `STOCK` to a matching FFmpeg H.264 stock build. The check always runs the three retained profile inputs and eight generated phase/field inputs. To reproduce all 28 streams, give `--extended` the complete 20-stream reconstruction evidence directory. The six generated bidirectional bitstreams and two complementary-field streams require no external encoder.

```sh
PORT=ports/ffmpeg/h264_mc_chroma
WORK=.research-cache/ffmpeg/h264-mc-chroma
python3 "$PORT/native_build.py" --native-c "$CORE/.lake/build/bin/nativeC" \
  --runtime "$CORE/runtime" --out "$WORK"
python3 "$PORT/check.py" --stock "$STOCK" --vive "$WORK/vive" --runtime "$CORE/runtime" \
  --extended "$RECONSTRUCTION_STREAMS" --evidence "$WORK/evidence" --json "$WORK/results.json"
python3 "$PORT/bench.py" --stock "$STOCK" --vive "$WORK/vive" --streams "$WORK/evidence" \
  --work "$WORK/bench" --json "$WORK/timings.json" --cpu 42
```

The source implements the interpolation in FFmpeg's `libavcodec/h264chroma_template.c`, copyright Fabrice Bellard and Michael Niedermayer. The adapted port and FFmpeg patch context retain LGPL-2.1-or-later. The configure option uses `--enable-version3` consistently with the other Vive registrations. [LGPL 2.1](../upstream/licenses/COPYING.LGPLv2.1) · [LGPL 3](../upstream/licenses/COPYING.LGPLv3)
