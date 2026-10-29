# FFmpeg 8.1.1 port inventory

<!-- inventory-summary -->

At Vive `127e50cc`, **0 of the 2,304 configurable upstream registry entries have a complete source-owned port**. Checked Vive code participates in 94 entries through a callback or shared helper. 37 more have a selected standalone implementation, 6 have documented native dispatch only, and 2,167 have no evidenced implementation or specifically attributed dispatch in this review. Each name, its implementation evidence and the unported complement appear in the [machine-readable inventory](inventory.json). [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

| Upstream role | Configurable names | Source-owned | Partial callback | Partial standalone | Foreign dispatch only | Unported |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| decoders | 607 | 0 | 47 | 6 | 1 | 553 |
| encoders | 275 | 0 | 36 | 8 | 1 | 230 |
| hwaccels | 77 | 0 | 0 | 0 | 0 | 77 |
| demuxers | 366 | 0 | 1 | 11 | 1 | 353 |
| muxers | 184 | 0 | 1 | 8 | 0 | 175 |
| filters | 593 | 0 | 3 | 1 | 0 | 589 |
| parsers | 68 | 0 | 2 | 3 | 0 | 63 |
| bsfs | 50 | 0 | 4 | 0 | 0 | 46 |
| protocols | 54 | 0 | 0 | 0 | 3 | 51 |
| indevs | 20 | 0 | 0 | 0 | 0 | 20 |
| outdevs | 10 | 0 | 0 | 0 | 0 | 10 |
| **Total** | **2,304** | **0** | **94** | **37** | **6** | **2,167** |

<!-- /inventory-summary -->

The later [Linux packet-filter qualification](linux-public-bsfs/README.md)
records two named registrations, `chomp` and `dump_extradata` (`dump_extra`), at
public `dc277de0`. Its source and result records are separate from this dated
global classification.

At `1272d697`, the registered `settb` video filter and `asettb` audio filter run checked configuration and activation callbacks. They rescale frame and end-of-stream timestamps, propagate demand and errors, and release a frame if an injected read fails. FFmpeg evaluates the user expression and owns the filter graph and frames. The Linux comparison used the original H.264 and Broadcast Wave FATE media over files and pipes. [Implementation and reproduction](../avfilter/settb/README.md) · [Linux results](../avfilter/settb/qualification-linux.json)

The later MACE qualification covers two decoder names, `mace3` and `mace6`. On FFmpeg 8.1.1 the Vive decoders matched stock on the four original QuickTime FATE movies, including file and pipe input. The combined media build retains the same registered names. These two decoders have a separate evidence record from the historical global table above. [Implementation and reproduction](../mace/README.md) · [Clang results](../mace/qualification.json)

Each row counts one configurable role and name. Encoding and decoding are distinct roles. Four mandatory filters, `abuffer`, `buffer`, `abuffersink` and `buffersink`, are outside the 593 configurable filters. They remain upstream. The generator reconciles all eleven `configure --list-*` lists with their extern declarations and retains every unported name. [Pinned configure](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/configure) · [Named complements](inventory.json)

A complete entry would own the upstream component's public setup, options, media algorithm, error behavior and teardown. A partial callback executes checked code inside an opt-in registered FFmpeg path. A partial standalone entry implements a comparable profile in a separate command or caller. If several paths qualify, the table counts the strongest status once and the JSON retains every evidence card. A stock fixture encoder, oracle decoder, CLI format alias or linked library does not by itself establish ownership of its registration.

## Executable configurations

The recorded macOS arm64 pair at Vive `1a6d1a5a` had 37 decoders, 35 encoders, 31 demuxers, 31 muxers and 21 filters in the focused configuration. The built-in pair had 502, 176, 359, 181 and 443 respectively. In each configuration stock and candidate advertised the same names. The two candidate builds had 69 checked imports across 16 caller objects. Stock had zero. The built-in pair also ran the MPEG-4/AAC MP4 pipeline. These are measured rosters at the stated revision. The feature-specific receipts below qualify later work. The build driver at the inventory pin includes newer optional patches, and the dedicated FFV1, disc-framing and SMPTE 302M builds have their own qualification. [Focused build and imports](combined/1a6d1a5a/checked-build.json) · [Focused media](combined/1a6d1a5a/checked-media.json) · [Built-in build and imports](combined/1a6d1a5a/builtin-build.json) · [Built-in media](combined/1a6d1a5a/builtin-media.json) · [Build driver](../upstream/media_build.py)

The previous registry review at `b4f0c5c8` counted 92 partial callbacks, 28 standalone-only entries, six native dispatches and 2,178 unported entries under the same 2,304-name denominator. The newer build driver is pinned at `127e50cc`. Its feature wiring and the earlier matched combined binaries have different source revisions. [Previous inventory](https://github.com/vive-code-lang/vive/blob/34d5bbecc32b57fcf6e4d333aaa0bf03de875e2e/ports/ffmpeg/results/inventory.json)

## Named coverage at Vive `127e50cc`

| Area | Counted roles and limits |
| --- | --- |
| PCM and SMPTE 302M | The combined AVCodec run exercised 35 software `pcm_*` decoders and 31 encoders. Pristine configure lists 37 and 33. The two additional names, `pcm_alaw_at` and `pcm_mulaw_at`, require AudioToolbox and remain unported in both directions. The 25 linear registrations include S24BE. G.711 adds two, the special formats add six decoders/two encoders, and DVD/Blu-ray add two in each direction. Checked disc framing also plans headers, packet geometry and carry. Separate software codec `s302m` adds one encoder and one decoder. FFmpeg retains packet/frame storage and MPEG-TS transport. [Combined PCM names, calls and tests](../pcm/registry-framing.json) · [Special PCM](../pcm/special/README.md) · [Disc framing](../pcm/disc/framing/results.json) · [SMPTE 302M](../pcm/s302m/registered.json) |
| MP3, FLAC and IMA | The registered `mp3` and `mp3float` decoders run checked Layer III side information, signed Huffman reads, scalefactor exponents and reorder. Fixed antialias is checked in the scalar path. The independent fixed decoder implements the remaining DSP and delivered the same S16LE as stock on 30 inputs over files and pipes. A sample-rate change refused after a 345,600-byte prefix. Registered FLAC and IMA retain their negotiated profile limits. [Registered MP3](../mpaudio/registered-signed-results.json) · [Standalone MP3](../mpaudio/fixed_command.md) · [Registered FLAC](../upstream/flac.md) · [FLAC encoding](../upstream/flac_encode.md) · [IMA](../upstream/ima.md) |
| FFV1 and QTRLE | FFV1 now runs complete Rice rows, range-row prediction/reconstruction and slice footer/CRC logic in both software codecs. All 70 registered frames matched on the qualified profiles. A separate classic gray8 v0 encoder and decoder matched 90 stock packets. Some damaged streams refuse earlier than stock. FFmpeg retains frame allocation, arithmetic coding and broader profiles. QTRLE decode covers eleven depths and encode covers four layouts. QOI implements RGB/RGBA frame coding in both directions. [FFV1 profiles and damage behavior](../ffv1/rows/README.md) · [QTRLE decode](qtrle/depths.json) · [QTRLE encode](qtrle/encode-history-media.json) · [QOI](../upstream/QOI.md) |
| H.264 and HEVC | Shared NAL helpers contribute to each software decoder and parser. H.264 also has twelve residual DSP slots, 52 little-endian intra-prediction slots, checked CAVLC residuals and six chroma motion slots with 64 fractional phases at five bit depths. These all overlap one H.264 decoder entry. Luma quarter-pixel motion, CABAC, deblocking and reference management remain upstream. [NAL](../h264_nal.md) · [Residual DSP](../upstream/h264_idct.md) · [Prediction](../upstream/h264_pred.md) · [CAVLC](../h264_entropy/results.json) · [Chroma motion](../h264_mc_chroma/README.md) |
| Images | Registered PNG and APNG decoders call checked scanlines. The separately exercised Surface Paeth scalar uses those same names. Standalone PNG reads 15 static color/depth combinations to RGBA8 and writes ten raw layouts with zlib. Standalone APNG reads, composes, encodes and copies animated files, with timing, repeat and disposal. Its decoder overlaps the registered scanline status. Its encoder, demuxer and muxer are standalone. [Registered PNG](../upstream/png.md) · [Surface Paeth](../surface/runtime.md) · [Static reader](../png_file.md) · [Static writer](../png_encode.md) · [APNG command and recorded comparisons](../apng/CLI.md) |
| JPEG, WebP and Netpbm | The standalone MJPEG reader supports selected four-component streams including subsampled 12-bit alpha. The VP8L implementation reads consecutive RIFF packets and decodes static lossless pictures, including all four inverse transforms. Its single-frame encoder accepts both explicit `libwebp` and `libwebp_anim` selections. The stock registrations, lossy VP8, animation and general incremental parsing remain outside that work. Netpbm covers PBM/PGM/PPM/PAM in both codec directions and P1–P6 stream framing. [JPEG limits](../mjpeg/README.md) · [WebP decode](../webp/decode-results-macos.json) · [WebP CLI and frame boundaries](../webp/cli-results-macos.json) · [Netpbm](../pnm/packets.md) · [PAM](../pam/README.md) |
| Audio and video containers | Progressive planar 4:2:0 Y4M is the registered AVFormat callback pair. WAVE and AIFF each have a separate standalone reader/writer. WAVE covers integer PCM and admitted G.711, RIFF/RF64/BW64/RIFX reads, wide headers and streamed output. AIFF/AIFF-C covers one uncompressed PCM stream, eight representations, metadata, file and pipe packetization. Compressed AIFF-C and the general registered formats remain upstream. [Y4M](../upstream/y4m.md) · [WAVE limits and tests](../wave/wide.md) · [AIFF qualification](../aiff/macos-qualification.json) |
| AVI, Ogg and Opus | Both AVI roles have standalone profiles for RIFF, OpenDML, selected video and PCM, with regular-file indexes and streaming output. Both Ogg roles have standalone FLAC page, lacing and granule handling. The Opus packet parser matched 325 registered-parser duration observations for complete packets. Its two documented malformed framing differences and MPEG-TS boundaries remain open. [AVI](../avi/README.md) · [Ogg](../ogg/README.md) · [Opus](../opus/results.json) |
| Matroska | The standalone reader handles MPEG-4 Part 2, AVC, FFV1, PCM16, FLAC, AAC-LC and family-zero Opus tracks, including lacing and discard padding. Complete blocks can be emitted before EOF. The Matroska reader and probe share indexed section traversal. General media seeks, codecs and CRCs remain open. The two-stream writer emits MPEG-4/PCM clusters, tags and seekable cues. Copying packets supplies no AAC or Opus waveform coverage. [Reader](../matroska/README.md) · [Opus packets and trim](../matroska/opus-results.json) · [Index traversal](../matroska/sections.vive) · [Writer](../mkv_mux/README.md) |
| Bitstream and frame filters | Registered `chomp`, configure `dump_extradata` (CLI `dump_extra`), `text2movsub` and `mov2textsub` run checked byte handling and packet custody. The last two convert timed-text envelopes. Their checked reject branches and the native release paths were exercised through AVBSF. The other 46 configurable BSFs remain unported. The software transpose, S16 volume and integer resampling paths have registered comparisons. Horizontal flip remains a standalone profile. [AVBSF custody](../bsf/custody-results.json) · [Timed-text filters](../bsf/movsub-results.json) · [Transpose](../transpose/README.md) · [Volume](../upstream/volume.patch) · [Resampling](../swresample/README.md) · [Hflip](transcode/hflip/README.md) |

## Tools, libraries and hardware

All three programs now have partial coverage. Real `ffmpeg` ran the checked argument splitter on 34 argument cases, six media commands and two grouping-allocation failures. Its option setters and scheduler remain upstream at this cut. The independent `vive-ffprobe` handles selected WAVE, AIFF and Matroska records with six writers, including chapters and structured errors. The separate `vive-ffplay` plays WAVE or FLAC audio and Y4M video through SDL2. Its recorded run used headless SDL backends. Multiplexed A/V sync and physical device playback remain open. [Argument groups](../fftools/results.json) · [Standalone probe](../probe/README.md) · [Player results](../play/results/qualification.json)

The generator attributes 30 upstream program C translation units, 198 ffmpeg, 81 ffplay and 74 ffprobe literal option spellings, including shared and conditional names. FFprobe declares 66 section IDs and nine formatters. Dynamic AVOptions, stream specifiers and interactions still need their own qualification. [Upstream programs](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/fftools/Makefile)

| Library | Checked-in public headers | Generated public headers | Principal native responsibility |
| --- | ---: | ---: | --- |
| libavcodec | 25 | 0 | Codecs, packets, parsers, bitstream filters and codec acceleration |
| libavdevice | 3 | 0 | Device registration, capture/playback and controls |
| libavfilter | 5 | 0 | Graph construction, negotiation, scheduling, sources and sinks |
| libavformat | 4 | 0 | Format discovery, demux/mux, seeking, AVIO and protocols |
| libavutil | 99 | 2 | Frames, buffers, allocation, dictionaries, timing, formats and hardware contexts |
| libswresample | 3 | 0 | Audio conversion, mixing, resampling and delay |
| libswscale | 3 | 0 | Pixel scaling/conversion, colorspace, ranges and native CPU dispatch |

FFmpeg’s install rules designate 142 checked-in public headers plus two generated libavutil headers, `avconfig.h` and `ffversion.h`. The JSON names each. All seven public ABIs remain upstream. Checked application routines cover five timestamp calculations and the seekable FLAC writer’s PCM MD5. Standalone swscale comparisons cover 17 same-size pixel conversions and nine packed layouts at selected point, bilinear and bicubic sizes. They do not replace the `sws_*` API or the registered `scale` filter. In an opt-in build the public `swr_convert` path and registered `aresample` graph use checked S16P/S32P FIR and one-tap point sampling. Stock retains the context, remaining formats and the ABI. These function/profile counts are independent of the registry denominator. [Timestamp arithmetic and actual clients](../avutil/time/README.md) · [PCM MD5](../flac_output.md) · [Packed conversion](../swscale/README.md) · [Packed resize](../swscale/geometry.md) · [Gray downscaling](../swscale/gray-horizontal/README.md) · [libswresample calls](../swresample/results.json) · [Resampling FATE](../swresample/fate.json)

The additional tables identify 14 hardware device types, 540 codec descriptors, 267 canonical pixel formats, 12 sample formats, 40 standard channel layouts and eight configure subsystems. The 137 optional external-library switches and 25 hardware-library switches describe dependencies, which can overlap the codec and hardware tables. The report names all 113 upstream FATE makefile fragments. The full FATE gate remains open. Individual media qualifications retain the FATE targets they ran. Enabled targets depend on configuration and available samples. No representation or dependency is added to the 2,304 role total. [Upstream install rule](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/ffbuild/library.mak) · [Hardware device types](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/hwcontext.c)

The scoped FATE receipts include eight matched MP3 targets, seven FFV1 targets and 156 resampling targets. Each count belongs to its own paired configuration. [MP3 targets](../mpaudio/registered-signed-results.json) · [FFV1 targets](../ffv1/rows/results/media.json) · [Resampling targets](../swresample/fate.json)

## What closes the full-port gate

1. **Source ownership.** Resolve every registry entry, all three command tools and the seven public library interfaces. Trace native dispatch and fallback on reachable success, failure and teardown paths. Identify allowed external dependencies explicitly. A supported registration still needs its upstream formats, options and interactions.
2. **Compatible behavior.** Build stock and Vive with the same features, pin their inputs and run applicable upstream FATE and independent differential suites. Exercise packets and frames, timestamps, streams, metadata, seek, device/network I/O, malformed and truncated inputs, allocation refusal, cancellation and cleanup. Record each unavailable test, sample, platform, device or optional library. A skipped target remains open on that profile.
3. **Public interfaces and deployable tools.** Validate ABI/layout and public symbols, lifetimes, library error behavior, CLI syntax, output/diagnostics, filter graphs, platform backends and real device/acceleration paths against matched configurations. A public-header tally or an upstream-hosted callback cannot pass these gates alone.
4. **Performance.** Measure verified equivalent work on named release binaries and the same hardware. Separate complete-command startup/throughput/peak memory from library callbacks, codec kernels and hardware acceleration. Preserve source/compiler identity, native fallbacks, raw results and uncertainty. The component counts measure none of these properties.

## Reproduce or update

`inventory.py` reads the archive cached by `reference.py`, which downloads the upstream commit by its full SHA. It runs only the eleven `configure --list-*` queries in a temporary directory, checks each result against its upstream extern declarations, reads the source registries and Makefiles, and validates every claimed source and evidence path at the recorded Vive commit. It reads both historical combined build/media receipts from Git and reconciles the qualified PCM names with the pristine configure list. A clean checkout at the exact upstream revision can be supplied with `--upstream`. [Generator](../inventory.py)

```sh
python3 ports/ffmpeg/inventory.py --check
python3 ports/ffmpeg/inventory.py --component decoders:h264
python3 ports/ffmpeg/inventory.py --component hwaccels:h264_vaapi
python3 ports/ffmpeg/inventory.py --write
```

To promote a component, update `VIVE_BASE` and the role-specific `CLAIMS` (or library-specific `LIBRARY_PROFILES`) after the implementation and its scoped evidence are committed. Name the registered or standalone path, native responsibilities, supported domain and applicable validation. Run `--write` to refresh the JSON, this table and the [PORTING.md summary](../PORTING.md), then `--check`. Only named claims are maintained; the complements and totals are derived. Unqualified changes stay out of the numerator. A new upstream pin requires rechecking the source registries, public headers and retained profile semantics.
