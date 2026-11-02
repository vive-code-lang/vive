# Registered Matroska packet delivery

These three studies measure the FFmpeg 8.1.1 Matroska demuxer through `av_read_frame`. The timed client uses its thread CPU and monotonic clocks inside each warm-file drain. It opens and closes the input outside those clocks. The report also gives whole-process clocks, packet counts, payload bytes, raw sample order and paired ratios. The decoder checks run separately.

| Study | Inputs | Checked providers |
| --- | --- | --- |
| `ffmpeg-matroska-blocks` | Ordinary, Xiph, fixed, EBML and maximum 256-frame laces | Registered `matroska_parse_laces` and the checked block-size reader |
| `ffmpeg-matroska-fifo` | Four tracks muxed to a file or pipe, and two EBML-laced audio tracks | Registered push, pop and clear, with the original descriptor-copy and empty-poll factorial |
| `ffmpeg-matroska-frames` | Four-track input, shared PCM/FLAC laces, header-restored FLAC and five tracks including WavPack | Registered frame acquisition plus FIFO, and the matched FIFO-only control |

## Build once

Use Linux, Clang, Git, Make, and a built Core `nativeC` exporter. Supply a checkout of FFmpeg at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` (n8.1.1). Run from the Vive repository root. `VIVE_FFMPEG_CACHE` selects the same build root as the other FFmpeg product studies.

```sh
export VIVE_FFMPEG_CACHE="$PWD/.research-cache/ffmpeg"
python3 benchmarks/studies/ffmpeg/matroska_delivery/prepare.py \
  --ffmpeg-source /path/to/FFmpeg --cache "$VIVE_FFMPEG_CACHE/historical/matroska-delivery" \
  --core before /path/to/b5df8260c/core b5df8260c36f9208b1617c1a51c9fc84aace0bed \
  --core after /path/to/c6014b6e7/core c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd \
  --jobs 8
```

With no `--core`, preparation uses the current checkout. `--stock-build /path/to/build` reuses a configured FFmpeg tree with the same format and codec features. The builder keeps the original static libraries and replaces the registered Matroska object using that build's own compile and link recipes. The checked entries come from the same retained source as the C++/Rust native cases. The before compiler's entry file imports its built-in storage module. Preparation verifies the checked imports of every registered object and gives FFmpeg assertion strings the same source path for both compiler revisions.

## Run

```sh
./benchmarks/bench study ffmpeg-matroska-blocks
./benchmarks/bench study ffmpeg-matroska-fifo --fixture ebml --check-only
./benchmarks/bench study ffmpeg-matroska-frames --fixture stripped --artifacts /tmp/vive-mkv-frames
./benchmarks/bench study ffmpeg-matroska-fifo --cpu 22 --idle-sibling --rounds 9 --laps 256
```

The default is three rotating groups of 32 drains. `--idle-sibling` retains groups with at least one observed accounting tick and zero busy ticks on the pinned CPU's SMT sibling. Each report includes all attempts. Each correctness check uses both regular-file and actual stdin-pipe delivery. A separate instrumented object counts successful enqueues and dequeues, empty polls, high-water occupancy, and queued packets released on early close. The timed object runs the original calls without these counters.

The 61 kB compressed fixture archive contains nine containers and the audio, video and subtitle oracles. The four PCM packets and twelve FLAC packets come from the beginning, middle and end of the original bitexact capture, including both signs and widths of EBML lace differences. One fixed Block splits a 1,024-byte PCM packet into its 256 four-byte spans. The mixed and WavPack clips retain the first 1.1 seconds, with FFV1, FLAC, SubRip, WebVTT side data and the original WavPack reconstruction. Regular-file and pipe muxes keep distinct container layouts. The frame study compares public packet data, frame timestamps and sample counts, buffer offsets and sharing, and decoded audio samples, video pixels and subtitle text/times against the authored inputs.

## Linux qualification

On a Xeon Platinum 8573C with Clang 18.1.3, Core `b5df8260c` and `c6014b6e7` produced byte-identical files for the five exported procedures and all six linked packet-drain executables. Each of two timing windows retained all 216 rotating groups with an accounted, idle SMT sibling. The largest observed paired difference between identical pre/post products was 1.1%. The compressed JSON includes every group, raw clock, packet and byte count, queue high-water mark, decoded-frame observation, compiler revision and executable comparison. [Linux qualification](qualification-linux-x86_64.json.gz)

| Study | Default CLI time, including qualification | Post-unification drain CPU versus stock, across the two longer windows |
| --- | ---: | ---: |
| Block lacing | 0.31 s | 1.014–1.032× |
| FIFO, including copy/poll variants | 0.60 s | 1.036–1.060× |
| Frame acquisition plus FIFO | 0.83 s | 1.045–1.069× |

Adding checked frame acquisition to the checked FIFO increased drain CPU by 0.4–1.5% in the matched samples. On the shared EBML input, three PCM and nine FLAC packets shared the preceding packet's buffer. Restoring headers preserved all three PCM shares and produced twelve independent, padded FLAC buffers. The WavPack input delivered nine independently padded packets. Closing the 256-lace input after its first packet released the remaining 255 entries.

## Source and reproduction

| Retained artifact | Vive revision and original path |
| --- | --- |
| Block caller, ABI header, public drain and lacing timing | `045298cec1605fa59c459490b7c27801b19c71d9:ports/ffmpeg/matroska/blocks/` |
| FIFO caller, ABI and native adapter, post-close client and delivery timing | `99965a595a6314276ab6f36feb25e65d23e443c3:ports/ffmpeg/matroska/delivery/` |
| Frame caller, ABI and native adapter, public buffer probe, combined timing, FIFO factorial and independent confirmation | `4756f796abbe321450298ee69317993814044aa2:ports/ffmpeg/matroska/frames/` |

The retained patches contain the original `libavformat/matroskadec.c` hunks. Preparation sets each feature's configuration macro directly on that object. The historical reset and poll variants use the two source edits from `fifo_trials.py`. The corresponding Core component cases supply Clang C++ and Rust controls for lacing, queue operations and ownership. At the public FFmpeg boundary, stock FFmpeg is the control. The historical runs used Core `e216a76f8`, Clang 18.1.3, and much larger sample groups.

To recreate the fixture archive, run the included FFmpeg mux, lacing, header stripping and WavPack generators against the prepared stock build. They use the repository’s Matroska wire helpers and check the retained samples, pixels and subtitle cues against the independent source inputs before packaging them.

```sh
python3 benchmarks/studies/ffmpeg/matroska_delivery/capture.py \
  --stock /path/to/ffmpeg-build --out /tmp/matroska-fixtures.tar.xz
```

The retained Matroska port sources and clients are LGPL-2.1-or-later. FFmpeg keeps its upstream license and notices under `ports/ffmpeg/upstream/licenses/`. The original packet and frame workloads remain separate from the indexed Matroska writer at `f9a30c072`.
