# Registered RGB10 codecs

These studies open FFmpeg 8.1.1’s R210, R10k and AVrp codecs and call `avcodec_send_packet`/`avcodec_receive_frame` or `avcodec_send_frame`/`avcodec_receive_packet`. The input is the three-frame, 640×480 R210 FATE film. An independent RIFF reader recovers its three original packets, unpacks all ten-bit samples into G, B and R planes, and builds each codec’s expected wire. The original packet bytes and all 5,529,600 planar bytes agree with the archived native output. [Film model](film.py) · [Registered client](resident.c) · [FFmpeg decoder](https://github.com/FFmpeg/FFmpeg/blob/n8.1.1/libavcodec/r210dec.c) · [FFmpeg encoder](https://github.com/FFmpeg/FFmpeg/blob/n8.1.1/libavcodec/r210enc.c)

```sh
./benchmarks/bench study ffmpeg-rgb10-registered
./benchmarks/bench study ffmpeg-rgb10-row-placement
./benchmarks/bench study ffmpeg-rgb10-owners
./benchmarks/bench study ffmpeg-rgb10-row-control
./benchmarks/bench study ffmpeg-rgb10-row-placement --profile original
```

The bounded profile crops the same three frames to 160×120. Its R210 and AVrp packets have 192-pixel strides, while R10k has a 160-pixel stride. The owner study also checks the original 65×5 geometry, which produces 2,560-byte R210 and AVrp packets and 1,300-byte R10k packets. Use `--sample-file` for an existing FATE AVI, `--official-build` and `--git-build` for configured static SDKs, and `--before-core`, `--after-core`, `--frozen-core` and `--public375-core` for existing issuers. Each Core path contains its `.lake/build/bin/nativeC` and matching runtime headers. A cold cache builds the needed sources with Lake and Clang. Marked instruction counts require Linux Valgrind. [Builder](provider.py) · [Observer](observe.py)

## Xeon results

Each cell spans four paired thread-time medians on the original film, from two balanced orders and both FFmpeg source distributions. Stock is 1.000×. The checked column comes from the issuer comparison and the C columns come from the separate row-control cohorts. The two C encoders have identical object bytes. [Qualified results](qualification-linux.json) · [Process observations and marked profiles](results-linux.json.gz)

| Registration | Checked compact row | Native-width C | Fixed-layout C |
| --- | ---: | ---: | ---: |
| R210 decode | 1.736–1.758× | 1.725–1.759× | 1.039–1.076× |
| R10K decode | 1.708–1.764× | 1.679–1.739× | 1.045–1.060× |
| AVRP decode | 1.870–1.970× | 1.869–1.876× | 1.131–1.151× |
| R210 encode | 1.867–1.936× | 0.598–0.626× | 0.597–0.618× |
| R10K encode | 1.506–1.517× | 0.474–0.498× | 0.487–0.489× |
| AVRP encode | 1.498–1.984× | 0.317–0.322× | 0.314–0.321× |

The pre- and post-unification issuers produced eight identical provider objects and 18 identical complete executables. The recovered stock, external and local executables reproduced all 36 original guest counts exactly. Reissuing the historical sources reproduced eight retained archives byte for byte and placed all 180 recorded guest counts within −904 to +151 instructions of their originals. The 96 recovered R210 clock processes all passed the physical-sibling check. Across recovered and source-built elapsed cohorts, 3,480 accepted processes measured 156,960 warmed frames. Five rejected groups retain their 23 process observations. [Original counts and medians](original-measurements.json.gz) · [Fresh results](qualification-linux.json)

## Measurement boundaries

- **Registered clocks.** The client opens one codec context, warms its three frames, then clocks only send/receive. Input preparation, output writes and teardown happen outside those intervals. Codec allocations inside send/receive are timed. Each process returns three complete decoded frames or encoded packets. The full historical R210 clock ran 25 film passes, yielding 72 timed frames per process. The receiver records the process time separately and retains physical-sibling counters for every accepted and rejected group. [Original client and observations](original-measurements.json.gz)
- **Row placement.** The first registered release at `c64ecb9208` included short-backing and packet-padding repairs. The direct-row trial at `de06176046` compared frozen and public issuers and replaced only the decoder member in the frozen direct-loop archive in a separate arm. The compact study at `bf027d552c` tested a single loop against two helpers, two pixels at a time, mapped byte layouts and an explicit layout loop. The three series retain 36, 72 and 72 marked counts. Some labels reuse the same binary. The original db7, fdb and public375 full direct archives are byte-identical across all eight members. The receiver reconstructs the frozen issuer from its published source capsule and the public issuer from its Git revision. [Source variants](row-sources.json.gz) · [Historical count mapping](historical.py) · [Public issuer](https://github.com/vive-code-lang/vive/commit/3753275b06d92ad42bcf0e3e60f1854d1f11c82a)
- **Owner and refusal checks.** The original 330 callback inputs per arm exercise tagged packets, overlapping views, separate and shared backing, negative strides, held frames and packets, short owners and refused buffers. Another 24 cases put a protected page immediately after the declared range. The checked arms must return the recorded status and release counts. Legacy stock faults on 12 guarded inputs per SDK. For 24 ordinary stock inputs, the harness shortens only the declared red view, so its complete native output is checked against the retained wire for the same initialized full backing. [Original witnesses](original-witnesses.json.gz) · [Actor](actors.c) · [Protected ranges](guard.c)
- **Controlled C rows.** Each control keeps the post-unification public export, checked span bounds, checked frame and packet calls, FFmpeg owner and overlap handling, and six other archive members. Only the two private numeric sample bodies change. The plain C arm uses explicit bytes. The next arm uses unaligned fixed-width loads and stores, and the final arm selects FFmpeg’s three channel layouts before the decode loop. Other shifts retain the general implementation. The direct ABI check covers offset buffers, zero widths, extra layouts, full-width input samples and refused spans. [Numeric controls](numeric_rows.h) · [ABI checks](row_checks.py) · [Original adapter](source/ports/ffmpeg/rgb10/rgb10_adapter.h)

The source distributions use separate stock SDKs. Comparisons pair arms within each distribution. The newly recorded elapsed results use the registered AVCodec client on one Xeon core. Earlier whole-command, fatal-sanitizer and PowerPC results remain in the historical observations. The source bundle retains the original FFmpeg licensing. [FFmpeg LGPL notice](../../../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)
