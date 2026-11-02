# Registered AMR speech decoding

These workloads run FFmpeg 8.1.1's original narrowband and wideband speech decoders on speech encoded by OpenCORE and VisualOn. The default uses the first 72 packets of each mode-changing stream. That covers nine complete NB mode cycles and eight WB cycles. The three products use stock FFmpeg, separately linked Vive callbacks, or the same checked callbacks compiled inside their FFmpeg callers. The FFmpeg and Core compiler revisions are independent. The native pitch microbenchmarks provide the separate Clang++ and Rust controls. [Speech fixture provenance](fixtures/README.md)

## Prepare once

Build Core's `nativeC` target first. Supply the pinned n8.1.1 Git codeload archive and choose a cache directory. Each FFmpeg product includes the AMR format, parser and decoder components. The external and embedded builds enable all three Vive adapters. Preparation also links a small AVCodec client against each build's own FFmpeg libraries.

```sh
cache=/tmp/vive-amr-products
python3 benchmarks/studies/ffmpeg/amr_decode/prepare.py \
  --cache "$cache" --archive /path/to/n8.1.1.tar.gz --cc clang -j 12
```

The build writes `historical/amr-decode/setup.json` with source-preparation time, each product's build time and total elapsed setup time. On the qualification Xeon, building all three products with 36 total make jobs took 25.92 seconds. The routine benchmarks reuse those executables. Use `--arm external` or `--arm embedded` to build a single integration mode. A different `--ports` tree selects a historical provider source, and `--core` and `--native-c` select its compiler and runtime. Use a separate cache for each such build. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/commit/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

## Run or inspect one mode

```sh
./benchmarks/bench study ffmpeg-amr-decode -- --cache "$cache"
./benchmarks/bench study ffmpeg-amr-command -- --cache "$cache"
python3 benchmarks/studies/ffmpeg/run.py amr-decode-modes \
  --cache "$cache" --job nb-6 --rounds 2 --artifacts /tmp/vive-amr-10200
```

`nb-0` through `nb-7` select the eight NB speech modes. `wb-0` through `wb-8` select the nine WB modes. `nb-mixed` and `wb-mixed` cycle through every speech mode in their band. Use `amr-command-modes` to make the same selection on the complete command. Repeat `--job` to select several inputs. Add `--cpu N` on Linux to pin the receiver and its children.

The resident client reads and clones the demuxed packets, decodes once to warm up, then times two passes. Each pass creates a single-threaded AVCodec decoder, sends the prepared packets, receives all frames, flushes and closes it. The report separates packet preload, warmup and inner decode time from the entire client process. Each timed pass checks the decoded frame, sample and byte counts and sums the first binary32 sample of every frame. The separate FFmpeg qualification compares every byte of mono f32le PCM. On the same archived stock decoder, the short NB stream took 6.16 µs per frame against 6.01 µs on the full 276-frame stream. WB took 12.65 µs and 12.57 µs respectively.

The complete-command clock includes process startup, format admission, parsing, decoding, s16le conversion and writing through `pipe:1`. The receiver redirects stdout to the null device during timing, as in the original command experiment. Its qualification invocation captures and compares complete PCM. `--artifacts` retains the input, each arm's full qualification output, samples and report. Both clocks report per-process CPU and peak RSS.

## Replay an original cohort

Each decoder profile uses the original 276-packet speech files and six timed passes after one warm decode. Use the indicated round count to reproduce its measured cohort size. The command profile uses the original 276-frame mixed stream and the same stream repeated to 3,312 frames, with one container header. [Original sources and paired observations](history.json)

| Profile | Speech modes | Arms | Rounds | Timed processes |
| --- | ---: | ---: | ---: | ---: |
| `amr-decode-fields-full` | 6 | 3 | 12 | 216 |
| `amr-decode-wb-pitch-full` | 4 | 5 | 10 | 200 |
| `amr-decode-nb-pitch-full` | 4 | 5 | 10 | 200 |
| `amr-decode-low-pulses-full` | 8 | 5 | 10 | 400 |
| `amr-decode-five-track-full` | 4 | 5 | 10 | 200 |
| `amr-decode-eight-pulse-full` | 4 | 5 | 10 | 200 |
| `amr-decode-gains-full` | 5 | 5 | 10 | 250 |
| `amr-command-full` | 4 lengths/bands | 3 | 12 | 144 |

The three-arm profiles use `stock`, `external` and `embedded`. A five-arm profile also needs `previous-external` and `previous-embedded`. The history record gives the previous and candidate source revisions and the issuer evidence for each stage. A run against today's products measures today's compiler on that cohort. To reissue the gains experiment, use the recorded `9fd6fc95` and `fad99fae9` source trees and the `8cb65a78` compiler. For the low-pulse stage, the retained issuer ID `14ee18b984` identifies the `core/` Git tree at public revision `c07a45d9b`. Existing FFmpeg build directories can be attached without rebuilding their libraries.

```sh
python3 benchmarks/studies/ffmpeg/amr_decode/prepare.py --cache "$cache" \
  --sdk previous-external=/path/to/previous/external \
  --sdk previous-embedded=/path/to/previous/embedded
python3 benchmarks/studies/ffmpeg/run.py amr-decode-gains-full \
  --cache "$cache" --rounds 10 --artifacts /tmp/vive-amr-gains
python3 benchmarks/studies/ffmpeg/run.py amr-command-full \
  --cache "$cache" --rounds 12 --artifacts /tmp/vive-amr-command-full
```

A retained historical client can be supplied with `--arm NAME=/path/to/client` and its matching qualification program with `--arm NAME-ffmpeg=/path/to/ffmpeg`. Those original clients report the seven decoder measurements. Newly built clients also report their packet preload and warmup clocks. The archived ratios are medians of paired observations and their middle halves. The fresh smoke runs and short default samples have their own scope.

On an Intel Xeon Platinum 8573C, all 1,666 archived resident-client calls and 144 complete FFmpeg processes ran again. The paired resident medians ranged from 0.994× to 1.034× stock across the seven stages. The four complete-command medians ranged from 0.991× to 1.003× stock. The gain study used the five original timing clients and rebuilt both public FFmpeg revisions with their original Core compiler for complete PCM comparison. The compact receipt includes the ratios for each stage and mode, the setup duration, and the separate two-round quick run. [Linux qualification](qualification.json)

DTX, truncated terminal frames, multichannel headers and streams assembled from random mode bytes remain correctness inputs. The decoder's exhaustive pitch, pulse and gain-table checks also stay outside the timing clock. Use the original port checker for those cases. [AMR decoder qualification](../../../../ports/ffmpeg/amr_bits/check.py)
