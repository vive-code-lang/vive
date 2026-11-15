# Porting FFmpeg

FFmpeg 8.1.1 is the executable target. The standalone tools establish what Vive itself implements. Paired builds of upstream FFmpeg run selected Vive modules through the original registered APIs, which preserves the surrounding scheduler, option handling, demuxers and optimized stock dispatch. A passing upstream transcoding command counts as a Vive result only for the paths it actually exercised. [Component inventory](results/inventory.json) · [Release builds](upstream/media.md)

For runnable entry points, use the [command and component guide](README.md#find-a-command-or-component). Historical native `map` timings used a compiler-rendered traversal; Core `fc13a806` removed that path. Those timings remain evidence only for their named revisions. [Native boundary](../../core/runtime/README.md)

## Full-port acceptance

<!-- inventory-summary -->

At Vive `127e50cc`, 0 of FFmpeg's 2,304 configurable role/name pairs have cleared full-source acceptance. Checked code runs in 94 registered entries. Another 37 have standalone implementations of selected profiles, 6 have only documented native dispatch, and 2,167 remain unported. The three commands have partial coverage. All seven public library ABIs, four mandatory buffer filters and the full FATE matrix remain open. [Registry, tool, library and FATE inventory](results/inventory.md)

<!-- /inventory-summary -->

The later [Linux packet-filter qualification](results/linux-public-bsfs/README.md)
records the public `chomp` and `dump_extra` callbacks at `dc277de0`, including
packet ownership, refusal, source interventions and file/pipe results. It is a
two-role addendum to the dated inventory above.

A complete port must run the three commands and cover the configured public APIs, media behavior, error paths, resource lifetimes and applicable hardware on named platforms. The standalone commands exercise what Vive can run without upstream libavcodec or libavformat. Registered substitutions use upstream option handling and isolate the exact procedures reached inside real commands. Comparisons retain whole decoded media, packet timing, output/exit behavior, and evidence of executed checked code. Feature, API and performance claims need separate evidence.

| Workload | Verified behavior | Work still open |
|---|---|---|
| Audio | Registered PCM processing covers 35 software decoders and 31 encoders. FLAC streams 4–32-bit PCM at one to eight channels. Explicit fixed MP3 decoding to S16LE matched stock on 30 sources over files and pipes. | Other codec modes, rate changes, resampling and channel mixing. [PCM registrations](pcm/registry-framing.json) · [FLAC](flac_stream.md) · [MP3](mpaudio/fixed_command.md) |
| Static and animated images | Standalone PNG covers all 15 legal color-type/depth combinations and Adam7. Other checked profiles include P1–P7 Netpbm, 8/12-bit JPEG with alpha, static lossless WebP, and APNG. | Lossy and animated WebP, remaining image profiles and options. [PNG](png_file.md) · [JPEG](mjpeg/) · [WebP](webp/) · [APNG](apng/) |
| Stateful video | QTRLE covers all decoder depths and four encode formats. Registered H.264 decoding exercises residuals, intra prediction, CAVLC and subsampled chroma motion. FFV1 exercises full Rice rows, selected range-row operations and slice footers, plus a standalone gray8 v0 codec. | H.264 luma inter prediction, reference management, CABAC, other codecs and profiles. [QTRLE](upstream/qtrle_encode.md) · [H.264 chroma](h264_mc_chroma/) · [FFV1](ffv1/rows/) |
| Containers | Checked profiles read and write AVI, Ogg FLAC and Matroska. The Matroska reader handles selected Opus packets, lacing and discard padding. Four registered bitstream filters run checked packet operations. | General format registration, seeks, codec mappings, protocols and the remaining bitstream filters. [AVI](avi/) · [Ogg](ogg/) · [Matroska](matroska/) · [Registered filters](bsf/) |
| Commands | Real FFmpeg runs a checked option splitter. Standalone ffprobe emits selected WAVE, AIFF and Matroska records through six writers. Standalone ffplay exercises WAVE/FLAC audio and Y4M video on SDL2 dummy backends. | Complete option behavior, probe formats/fields, multiplexed A/V playback, physical device coverage and upstream CLI parity. [Argument handling](fftools/) · [Probe](probe/) · [Player](play/) |
| Libraries and language | Five checked timestamp routines cover public packet clocks. Seventeen packed-pixel conversions have stock comparisons. A resumable checked unary reader now handles FLAC frames spanning an open pipe. Typed finite byte layouts share the 21 ordinary PCM maps. | Broader libavutil, libavfilter, libswscale and libswresample APIs, compiler throughput, and whole-application cost. [Time arithmetic](avutil/time/) · [Packed pixels](swscale/) · [PCM source and compiler comparison](pcm/README.md) |
| Surface authoring | A Surface Paeth scalar runs inside real PNG and APNG decodes. | Author and test a complete row with Surface byte views and loops. Preserve frozen C and Core first submissions, repairs and source-token counts. [Authoring trials](authoring/) |

For a new format profile, fix the supported sample formats, options and timing semantics before implementation. Retain actual stock media or independently generated pixels and samples. Run both implementations through the same API, including malformed input, allocation refusal and partial I/O. When the codec can produce different valid encodings, compare the decoded media and packet timeline and record both compressed sizes. A refusal probe or call trace distinguishes executed checked code from an upstream fallback.

The compressed-video reference compares a direct FFmpeg transcode with raw decoded pixels reopened in a second process. On the 29-frame source the decoder released its last picture at 1,168 ms after EOF, and the stock encoder emitted two more packets after its own flush. All four checked build profiles matched twelve cases on each of two hosts. Native ARM and x86 encoders produced four different packets on the same input, so the checked pipeline is graded against stock on the same host. [Reference commands](results/recode/stock/) · [Checked output and frame custody](results/recode/checked/) · [Whole-command performance](results/recode/bench-runs/a096baa/)

The parallel recoder cut elapsed time by 32% and 33% relative to serial Vive on the two longer M5 clips and by 38% on the two-core Xeon. It took 1.027× and 1.030× stock time on M5 and 0.982× and 1.005× stock time on Xeon. The worker procedures own send, receive, retry and drain. The native adapter owns pthread startup, queue synchronization and cancellable I/O. [Two-worker measurements, source cost and ownership checks](results/recode/parallel/)

The horizontal-flip path keeps decoded reference pixels immutable and writes the filtered result into fresh planes. On each host, refusing the fourth picture’s allocation preserved all three original planes and every subsequent decoded picture, including the one released at EOF. At 320×192 and 640×360 the full filtered command took 1.038× and 1.041× stock time on the M5 and 0.949× and 0.990× on the two-core Xeon. [Filtered command](recode/README.md#horizontal-flip) · [Measurements and source-language implications](results/recode/hflip/)

The audio/video command binds a pending audio packet to its writer. Its three natural-EOF cases matched stock’s 56 output packets, decoded pictures and PCM on each host. The `00f9b02` release also matched stock’s physical Matroska duration, including the case where the duration is unknown. Its medium and large elapsed times were 1.055× and 1.029× stock on the M5, and 0.983× and 1.013× on the two-core Xeon. [Two-stream command, source costs and both benchmark cohorts](results/recode/av/)

Measure registered callbacks separately from process startup and file I/O. Keep scalar, optimized stock and checked code in the same workload and compiler cohort when comparing performance. Source-token claims use frozen files and named tokenizers. A first-author trial also records build success, held-out results and repairs; claims about total model cost need separate usage evidence. [Language changes and measurements](language.md) · [First-author trials](authoring/)
