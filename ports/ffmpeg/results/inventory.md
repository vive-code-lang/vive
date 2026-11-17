# FFmpeg 8.1.1 port inventory

<!-- inventory-summary -->

At Vive `94d4da86`, **0 of 2,304 configurable FFmpeg roles have cleared full-source acceptance**. Matched executions reached checked code for 227 registered roles. Another 32 have a qualified standalone profile and 51 have a registered implementation awaiting role-specific qualification. The review found native dispatch alone for 5 and no attributed implementation for 1,989. The inventory gives the source, scope and evidence for each covered name and lists every remaining name. [Machine-readable inventory](inventory.json) · [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

| Upstream role | Names | Source-owned | Qualified callback | Qualified standalone | Registered, unqualified | Native dispatch only | Unported |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| decoders | 607 | 0 | 66 | 5 | 3 | 1 | 532 |
| encoders | 275 | 0 | 41 | 8 | 1 | 1 | 224 |
| hwaccels | 77 | 0 | 0 | 0 | 0 | 0 | 77 |
| demuxers | 366 | 0 | 50 | 8 | 6 | 0 | 302 |
| muxers | 184 | 0 | 41 | 7 | 26 | 0 | 110 |
| filters | 593 | 0 | 8 | 1 | 11 | 0 | 573 |
| parsers | 68 | 0 | 5 | 3 | 2 | 0 | 58 |
| bsfs | 50 | 0 | 16 | 0 | 2 | 0 | 32 |
| protocols | 54 | 0 | 0 | 0 | 0 | 3 | 51 |
| indevs | 20 | 0 | 0 | 0 | 0 | 0 | 20 |
| outdevs | 10 | 0 | 0 | 0 | 0 | 0 | 10 |
| **Total** | **2,304** | **0** | **227** | **32** | **51** | **5** | **1,989** |

<!-- /inventory-summary -->

`inventory_objects.py` reads the compiler’s dependency files from a configured build. It shows which original C translation units used a changed source or a provider header and which still compiled entirely from upstream source. This complements the registry inventory above. An unchanged caller can use a ported library, and a changed source can still contain native algorithms. [Build and interpretation](../upstream/media.md#inspect-native-source-inputs)

The unit is one configurable upstream role and name. A codec with an encoder and decoder contributes two roles. The four mandatory graph filters `abuffer`, `buffer`, `abuffersink` and `buffersink` sit outside the 593 configurable filters. All four still use FFmpeg. The generator reconciles the eleven configure lists with their upstream declarations. [Configure](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/configure)

A source-owned component implements its setup, options, media operation, errors and teardown. A qualified callback ran inside its registered FFmpeg path. A standalone qualification ran the comparable profile through a separate caller. A registered, unqualified entry has a checked call site and still needs a matched execution result for that role. Each name receives one status. Its record preserves overlapping claims, the source files and the qualification scope. A native fixture codec or dependency enabled during configure supplies no credit.

The source language is a separate question. Core and Surface both compile to checked Vive procedures. The authored Surface PNG predictor ran inside registered PNG and APNG decoders. Later Surface lifts measured individual procedures on M5 and Xeon. A procedure or callback comparison alone cannot establish that Surface owns an entire registration, command, library or device backend. [Registered Surface predictor](../surface/runtime.md) · [Paired source-language measurements](../../../benchmarks/results/2026-11-16-surface-lift/README.md)

## What the larger coverage groups implement

| Group | Evidence and remaining native work |
| --- | --- |
| Named image inputs | All 36 named image demuxers exercised checked detection, setup and packet handling. Generic `image2`, `image2pipe`, the JPEG XL registration and upstream codec implementations have separate boundaries. [Qualification](../imagepipe/qualification.json) |
| Elementary stream outputs | The 35 muxers in the matched writer cohort produced the same 4,414,747 source bytes across 261 packets. FFmpeg owns packet storage, interleaving and AVIO. The wider checked descriptor table and the subset of writers with runtime evidence have different memberships. [Results by format](../rawformat/encode/results-linux.json) |
| Image and audio codecs | GIF and TIFF share checked LZW. BMP, Sun Raster, MACE3/6, Creative YUV, Auravision v1 and QuickTime 8BPS have registered paths. Each codec has a separate domain and upstream ownership boundary. [GIF and TIFF](../lzw/README.md) · [BMP](../bmp/README.md) · [Sun Raster](../sunrast/README.md) · [MACE](../mace/qualification.json) · [CYUV/Aura](../cyuv/qualification.json) · [8BPS](../eightbps/qualification.json) |
| Containers and packet filters | Checked code handles selected MOV sample sizes, Ogg lacing, Matroska seeks and IVF headers. Audio and video bitstream filters have dedicated packet-state and refusal comparisons. The source cards distinguish these from stream copying through native containers. [MOV](../mov/registered/linux-results.json) · [Ogg](../ogg/lacing-results.json) · [Matroska](../matroska/seek/results.json) · [IVF](../vp8/ivf.md) · [Audio filters](../bsf/results/linux-x86_64/README.md) · [Annex B](../bsf/hevc_annexb/README.md) |
| Frame filters | `settb` and `asettb` rescale frames and EOF timestamps. `allrgb` controls frame demand, the cached image and teardown. `allyuv` runs checked rows with a native path for overlapping planes. FFmpeg retains graph negotiation and AVOptions. [Time-base qualification](../avfilter/settb/qualification-linux.json) · [Color-source ownership](../avfilter/testsrc/allrgb-ownership.md) |

The historical benchmark collection also rebuilds FFmpeg products from pinned source snapshots and patches. Some of those providers never shipped in this port. The inventory counts an implementation when the maintained tree contains its source and registered or standalone path. [Historical product receivers](../../../benchmarks/studies/ffmpeg/reservation_products/README.md)

## Find the implementation work

The source map traces all 2,304 roles to their upstream descriptor definitions, direct Makefile objects or objects selected by configure. At the coverage revision above they form 1,622 distinct sets of source files. A shared file points to work that can be developed together. Each role still needs its own execution evidence. The map also lists transitive helpers, architecture-specific objects, alternative providers and which roles select each dependency. [Source-map tool](../inventory_work.py)

The optional MIPS object `libavcodec/mips/mpegvideoenc_mmi.o` has no matching source in the pinned tree. The map preserves the upstream object name. GPU program objects resolve to their original OpenCL, CUDA, Metal and GLSL sources. [MIPS build rules](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/mips/Makefile)

| Work to share | Where to start |
| --- | --- |
| ADPCM packet and predictor logic | 57 decoder registrations compile the same decoder and data files. Ten encoders use a separate writer and the shared data. Group variants by their actual predictor, nibble order and block layout, then exercise each registered format. [Decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/adpcm.c) · [Encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/adpcmenc.c) |
| Raw audio and elementary output | 21 raw PCM input formats share the packet and seek code. Another 21 outputs share the PCM and elementary writer objects. The individual registration tracks its own codec, I/O and error behavior. [Raw input](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/pcmdec.c) · [Checked PCM packet handling](../pcm/format/README.md) · [Elementary writer evidence](../rawformat/encode/README.md) |
| Filter lifecycle and samples | 16 sources share `vsrc_testsrc.c`, including `allrgb` and `allyuv`. Twelve biquad names share one filter file. Compare setup, frame ownership and teardown once for the common path, then exercise each source's drawing routine or filter's coefficients. [Color-source boundary](../avfilter/testsrc/allrgb-ownership.md) · [Biquad source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavfilter/af_biquads.c) |
| Platform decoder adapters | AudioToolbox has 15 decoder names in one source file, Android MediaCodec has 11, CUVID has 10, and V4L2 M2M has nine. Track session and buffer handling separately from the decoder implemented by the platform. For example, the H.264 CUVID adapter requires CUVID and selects the H.264 Annex B filter. The H.264 VAAPI accelerator selects the software decoder. [CUVID wrapper](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/cuviddec.c) · [Upstream feature selection](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/configure) |
| Protocol backends | TLS has six alternative implementations in the pinned source. Its configure rule accepts a TLS library or platform provider and selects TCP. A result on one TLS backend applies to that backend. The same query distinguishes native device requirements, such as AVFoundation, Core Media and Core Video for macOS capture. [Protocol sources](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat) · [AVFoundation capture](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavdevice/avfoundation.m) |

### Recover an existing implementation

Across the FFmpeg studies the index reads 178 standalone Vive files, 387 plain patches and five compressed patches. It groups files by their original port directory or, when the original path is unavailable, their study. A group may contain just one procedure. Of the groups indexed at this revision, 141 include a physical Vive source or an entire source file added by a patch, 22 contain edits requiring a base file, two refer to source snapshots alone, and seven contain only adapters or test harnesses with identifiable upstream sites. The report gives the exact paths and manifests, identifies control files separately, lists quoted native entry points, and records upstream build switches. [Recovery indexer](../inventory_recovery.py)

Retained Vive source or a Vive delta connects to 56 roles through a descriptor named in the patch or a unique upstream source file. Another 196 roles share a touched file. A shared codec or muxer file leaves the specific role open. When a study retained only updates to Vive code, the map also identifies callers in a sibling patch from the pinned production tree. Those are leads for recovery. Stock arms, fixture encoders, compiler issuers and native adapters carry no port credit. For a selected provider, inspect the recorded alternate build branches and follow on-input fallback in the actual callback. The source index cannot establish which branch a production binary executed.

| Reusable source | Evidence to inspect before integrating |
| --- | --- |
| SGI, XWD and PCX | SGI and XWD retain codec implementation directories with both encode and decode sources and upstream patches. PCX retains an ordered patch set. Its driver patch adds the decoder and edits the header reader. [SGI source](../../../benchmarks/studies/ffmpeg/reservation_products/images/sgi/source/ports/ffmpeg/sgi_images) · [XWD source](../../../benchmarks/studies/ffmpeg/reservation_products/images/xwd/source/ports/ffmpeg/xwd_images) · [PCX manifest](../../../benchmarks/studies/ffmpeg/reservation_products/images/pcx/study.json) |
| ProRes and Smacker | The ProRes decoder study retains separate frame, coefficient, alpha and DSP providers. Smacker's demux index and packet work has its own registration. Its audio and video decoders also share an upstream codec file, so identify the affected codec callback before promoting either. [ProRes manifest](../../../benchmarks/studies/ffmpeg/reservation_products/video/prores-family/study.json) · [Smacker sources](../../../benchmarks/studies/ffmpeg/reservation_products/smacker) |
| Threshold and checksum output | The threshold study's patch adds checked sources and touches its unique registered filter file. The checksum study maps retained files to `ports/ffmpeg/hashenc`. Its shared upstream muxer source requires a per-name caller review. [Threshold patch](../../../benchmarks/studies/ffmpeg/reservation_products/filters/sources/aggregate/threshold.patch) · [Checksum manifest](../../../benchmarks/studies/ffmpeg/reservation_products/formats/checksum-muxers/study.json) |

Build the complete map once in scratch. Subsequent queries read the saved JSON. The existing study stager restores base files and applies patches in manifest order.

```sh
tool=ports/ffmpeg/inventory_work.py
map=/tmp/vive-ffmpeg-work.json
python3 "$tool" --archive "$FFMPEG_ARCHIVE" --out "$map"
python3 "$tool" --map "$map" --summary
python3 "$tool" --map "$map" --groups --status unported
python3 "$tool" --map "$map" --shared --status unported
python3 "$tool" --map "$map" --component encoders:sgi
python3 "$tool" --map "$map" --component protocols:tls
python3 "$tool" --map "$map" --source libavcodec/h264_cabac.c
python3 "$tool" --map "$map" --study images/pcx
python3 benchmarks/studies/ffmpeg/reservation_products/prepare.py stage pcx --sources /tmp/vive-port-sources
```

## Executable configurations

The recorded macOS arm64 pair at Vive `1a6d1a5a` had 37 decoders, 35 encoders, 31 demuxers, 31 muxers and 21 filters in the focused configuration. The built-in pair had 502, 176, 359, 181 and 443 respectively. In each configuration stock and candidate advertised the same names. The two candidate builds had 69 checked imports across 16 caller objects. Stock had zero. The built-in pair also ran the MPEG-4/AAC MP4 pipeline. These are measured rosters at the stated revision. The feature-specific receipts below qualify later work. The build driver at the inventory pin includes newer optional patches, and the dedicated FFV1, disc-framing and SMPTE 302M builds have their own qualification. [Focused build and imports](combined/1a6d1a5a/checked-build.json) · [Focused media](combined/1a6d1a5a/checked-media.json) · [Built-in build and imports](combined/1a6d1a5a/builtin-build.json) · [Built-in media](combined/1a6d1a5a/builtin-media.json) · [Build driver](../upstream/media_build.py)

Two earlier reviews used the same 2,304-name denominator. At `b4f0c5c8` the table counted 92 qualified callbacks. At `127e50cc` it counted 94 callbacks, 37 standalone profiles, six native dispatches and 2,167 unported roles. Both historical editions retain their exact machine-readable evidence. [First inventory](https://github.com/vive-code-lang/vive/blob/34d5bbecc32b57fcf6e4d333aaa0bf03de875e2e/ports/ffmpeg/results/inventory.json) · [127e50cc inventory and profiles](https://github.com/vive-code-lang/vive/blob/babc3a51a4e6151085c54ae27523cb03b9d30867/ports/ffmpeg/results/inventory.json)

## Tools, libraries and hardware

All three programs have partial coverage. Registered FFmpeg ran the checked argument splitter and applied grouped options, including allocation failures. The flat argument walker is wired into FFprobe and FFplay. Standalone FFprobe handles selected WAVE, AIFF and Matroska records through six writers. Standalone FFplay plays WAVE or FLAC audio and Y4M video on headless SDL backends. Registered FFplay callback studies exercise additional clock, read and presentation decisions. Full CLI behavior, synchronized playback and physical devices remain open. [FFmpeg option comparisons](../fftools/group-results-linux.json) · [Flat argument walker](../fftools/README.md) · [Standalone probe](../probe/README.md) · [Standalone player](../play/results/qualification.json) · [Registered player study](../../../benchmarks/coverage/ffmpeg-reservation-ffplay.json)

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

FFmpeg’s install rules designate 142 checked-in public headers plus two generated libavutil headers, `avconfig.h` and `ffversion.h`. The JSON names each. All seven public ABIs remain upstream. Checked application routines cover five timestamp calculations and the seekable FLAC writer’s PCM MD5. Public libavutil comparisons also exercise ten rational functions and the backpointer-copy API. One rational conversion retains native fallback for supported floating environments outside its checked domain. [Public rational calls](../avutil/rational/linux-public.json) · [Backpointer copy](../avutil/backptr/README.md) Standalone swscale comparisons cover 17 same-size pixel conversions and nine packed layouts at selected point, bilinear and bicubic sizes. They do not replace the `sws_*` API or the registered `scale` filter. In an opt-in build the public `swr_convert` path and registered `aresample` graph use checked S16P/S32P FIR and one-tap point sampling. Stock retains the context, remaining formats and the ABI. These function/profile counts are independent of the registry denominator. [Timestamp arithmetic and actual clients](../avutil/time/README.md) · [PCM MD5](../flac_output.md) · [Packed conversion](../swscale/README.md) · [Packed resize](../swscale/geometry.md) · [Gray downscaling](../swscale/gray-horizontal/README.md) · [libswresample calls](../swresample/results.json) · [Resampling FATE](../swresample/fate.json)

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

To record a component, update `VIVE_BASE` and add its role, source and evidence in [inventory_coverage.py](../inventory_coverage.py) after the covered revision is available. Use `registered_unqualified` when the patch is present and a matched role-specific execution is still outstanding. Preserve the evidence edition for a historical comparison. Name the registered or standalone path, native responsibilities, supported domain and applicable validation. Run `--write` to refresh the JSON, this table and the [PORTING.md summary](../PORTING.md), then `--check`. Only named claims are maintained; the complements and totals are derived. Unqualified changes stay out of the numerator. A new upstream pin requires rechecking the source registries, public headers and retained profile semantics.
