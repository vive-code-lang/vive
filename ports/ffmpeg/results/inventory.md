# FFmpeg 8.1.1 port inventory

<!-- inventory-summary -->

At Vive `9b794b2b`, **0 of the 2,304 configurable upstream registry entries have a complete source-owned port**. Checked Vive code participates in 70 entries through a callback or shared helper. 17 more have a selected standalone implementation, 8 have documented native dispatch only, and 2,209 have no evidenced implementation or specifically attributed dispatch in this review. Each name, its implementation evidence and the unported complement appear in the [machine-readable inventory](inventory.json). [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

| Upstream role | Configurable names | Source-owned | Partial callback | Partial standalone | Foreign dispatch only | Unported |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| decoders | 607 | 0 | 35 | 5 | 1 | 566 |
| encoders | 275 | 0 | 30 | 5 | 1 | 239 |
| hwaccels | 77 | 0 | 0 | 0 | 0 | 77 |
| demuxers | 366 | 0 | 1 | 3 | 2 | 360 |
| muxers | 184 | 0 | 1 | 2 | 1 | 180 |
| filters | 593 | 0 | 1 | 1 | 0 | 591 |
| parsers | 68 | 0 | 2 | 0 | 0 | 66 |
| bsfs | 50 | 0 | 0 | 1 | 0 | 49 |
| protocols | 54 | 0 | 0 | 0 | 3 | 51 |
| indevs | 20 | 0 | 0 | 0 | 0 | 20 |
| outdevs | 10 | 0 | 0 | 0 | 0 | 10 |
| **Total** | **2,304** | **0** | **70** | **17** | **8** | **2,209** |

<!-- /inventory-summary -->

Each row counts a `(registry, name)` pair. An encoder and a decoder with the same name count separately. The 593 filter names come from `configure --list-filters`. FFmpeg also emits four mandatory registrations outside that list: `abuffer`, `buffer`, `abuffersink` and `buffersink`. They have no Vive implementation. A source name can require an optional library or a particular OS, architecture or driver. For example, the recorded macOS built-in stock/hybrid profiles expose the same 502 decoders, 176 encoders, 359 demuxers, 181 muxers and 443 filters. The restricted profiles expose 15/13/16/16/21 respectively. These are configured binary rosters. Identical rosters establish that registrations were preserved, irrespective of which implementation a command executes. [Built-in receipt](combined/reverse/builtin-build.json) · [Restricted receipt](combined/reverse/checked-build.json) · [How FFmpeg constructs the component lists](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/configure)

## Which work these counts include

A complete source-owned registry entry would include its public setup, options, error and teardown behavior, as well as its media algorithm. A partial callback executes checked code inside an opt-in registered FFmpeg path. A standalone entry runs through a separate checked executable or direct caller. The inventory preserves every applicable evidence card when one name has several paths. It counts that name once in each direction under its strongest evidenced ownership.

| Published scope at `9b794b2b` | Count boundary and remaining implementation |
| --- | --- |
| **Linear PCM and G.711** | The built-in callbacks cover 25 named linear PCM decoders and the same 25 encoders, including integer, IEEE-bit and selected planar forms. S24BE already had a checked callback and counts once per direction. A-law and µ-law remain separate. FFmpeg owns frame storage, channel layouts, timestamps and incomplete-packet policy. Specialized PCM wire formats remain native. [25-codec evidence](../pcm/README.md) · [Direct source perturbation](../pcm/registered-fc5d5d53.json) · [G.711](../upstream/README.md) |
| **QTRLE, FLAC and QOI** | The QTRLE decoder covers all eleven coded depths and the encoder covers its four input layouts. The wide FLAC decoder covers 4–32 bits and 1–8 channels with verified STREAMINFO; the default encoder callback negotiates S16/S32 lanes for 16/24/32-bit output. Explicit compression levels and non-default predictor options select stock. QOI has checked full-frame payloads in both directions; FFmpeg still owns frame/packet lifetime. [QTRLE decode](../results/qtrle/depths.json) · [QTRLE encode](../results/qtrle/encode.json) · [FLAC decode](../upstream/flac.md) · [FLAC encode](../upstream/flac_encode.md) · [QOI](../upstream/QOI.md) |
| **H.264, HEVC and PNG callbacks** | H.264 and HEVC decoders and parsers call the shared NAL helpers. H.264 has twelve selected little-endian residual DSP slots; entropy decoding, prediction and other decoder work remain native. Registered PNG/APNG decoders use checked scanlines; FFmpeg retains their chunk, inflation, color and animation machinery. [H.264 callbacks](../upstream/h264_idct.md) · [NAL extraction](../h264_nal.md) · [PNG callbacks](../upstream/png.md) |
| **Standalone images** | PBM/PGM/PPM/PAM decode and encode in the default image command, and its PNG reader accepts all 15 static color/depth combinations to RGBA8. Separately qualified callers exercise a static PNG writer (ten raw formats and Adam7) and an 8-bit Huffman SOF0/SOF1/SOF2 JPEG decoder. The default image build at this pin links the PNG reader and Netpbm. The PNG writer uses zlib; JPEG excludes arithmetic, lossless and 12-bit coding. APNG encoding and native-depth PNG decode remain open. [Default build](../build.py) · [Netpbm](../pnm/README.md) · [PAM](../pam/README.md) · [Static PNG reading](../png_file.md) · [Static PNG writing](../png_encode.md) · [JPEG](../mjpeg/README.md) |
| **Standalone formats and filtering** | The Matroska reader visits every supported MPEG-4 Part 2 ASP/PCM16 track, handles fixed, Xiph and EBML laces and copies selected elementary streams. Its MPEG-4 `dump_extra` path has keyframe/all modes and suppresses duplicate prefixes. The registry is spelled `dump_extradata` in configure. Seeking, CRC verification, general codecs and side data remain open. The A/V recoder uses native libavformat. WAVE, native FLAC file/pipe and RGB/YUV hflip have their own partial profiles. [Matroska](../matroska/README.md) · [Stream copy](../matroska/copy-results.json) · [Two-stream recoder](recode/av/README.md) · [FLAC files](../flac_output.md) · [WAVE](../wav_stream.md) · [hflip](transcode/hflip/README.md) |

The historical built-in and restricted rosters above establish registration availability in those binaries. Each later family was qualified through the stock/candidate builds or direct caller named in its own evidence. In particular, `fc13a806` removed an earlier compiler whole-map replacement. Fresh registered PCM and image/codec fixtures identify their own compiler. Raw counts do not measure current performance. [Native lowering boundary](../../../core/runtime/README.md)

## Tools, libraries and hardware

All three upstream programs are named. The generator attributes all 30 checked-in `fftools` C translation units to their programs, including shared options, queues, formatters, scheduler, resource manager and playback renderer. It enumerates 198 distinct literal OptionDef spellings for ffmpeg, 81 for ffplay and 74 for ffprobe, including their common and conditional names. The FFprobe table has 66 section IDs and nine text formatters. These are source declarations. Dynamically resolved AVOptions, stream specifiers, alternate values and option interactions need their own behavioral tests. The Vive commands cover the documented profiles. At this pin, the linked packet-list command uses native format discovery. The separate standalone Matroska probe can enumerate its bounded tracks and physical packets. [Linked packet loop](../packet_probe/README.md) · [Standalone Matroska probe](../matroska/README.md) There is no admitted Vive ffplay. [Upstream programs and object membership](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/fftools/Makefile) · [Vive command profiles](../README.md)

| Library | Checked-in public headers | Generated public headers | Principal native responsibility |
| --- | ---: | ---: | --- |
| libavcodec | 25 | 0 | Codecs, packets, parsers, bitstream filters and codec acceleration |
| libavdevice | 3 | 0 | Device registration, capture/playback and controls |
| libavfilter | 5 | 0 | Graph construction, negotiation, scheduling, sources and sinks |
| libavformat | 4 | 0 | Format discovery, demux/mux, seeking, AVIO and protocols |
| libavutil | 99 | 2 | Frames, buffers, allocation, dictionaries, timing, formats and hardware contexts |
| libswresample | 3 | 0 | Audio conversion, mixing, resampling and delay |
| libswscale | 3 | 0 | Pixel scaling/conversion, colorspace, ranges and native CPU dispatch |

FFmpeg’s installation rules designate 142 checked-in public headers plus two generated libavutil headers, `avconfig.h` and `ffversion.h`. The inventory names each. The seven public library ABIs remain upstream. Five standalone libavutil timestamp routines have independent linked-oracle results. The packed-pixel converter covers 17 same-size directions and was compared with libswscale. Both are named under their libraries in the JSON and add zero registry entries. [Timestamp arithmetic](../avutil/time/README.md) · [Packed pixel conversion](../swscale/README.md) A header may contain many symbols, layouts and lifetime rules. The additional tables identify 14 hardware device types, 540 codec descriptors, 267 canonical pixel formats, 12 sample formats, 40 standard channel layouts and eight configure subsystems. The 137 optional external-library switches and 25 hardware-library switches describe dependencies, which can overlap the codec and hardware tables. The report also names all 113 upstream FATE makefile fragments; actual test targets depend on the build and available samples. No representation or dependency is added to the 2,304 role total. [Upstream install rule](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/ffbuild/library.mak) · [Hardware device types](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/hwcontext.c)

## What closes the full-port gate

1. **Source ownership.** Resolve every registry entry, all three command tools and the seven public library interfaces. Trace native dispatch and fallback on reachable success, failure and teardown paths. Identify allowed external dependencies explicitly. A supported registration still needs its upstream formats, options and interactions.
2. **Compatible behavior.** Build stock and Vive with the same features, pin their inputs and run applicable upstream FATE and independent differential suites. Exercise packets and frames, timestamps, streams, metadata, seek, device/network I/O, malformed and truncated inputs, allocation refusal, cancellation and cleanup. Record each unavailable test, sample, platform, device or optional library. A skipped target remains open on that profile.
3. **Public interfaces and deployable tools.** Validate ABI/layout and public symbols, lifetimes, library error behavior, CLI syntax, output/diagnostics, filter graphs, platform backends and real device/acceleration paths against matched configurations. A public-header tally or an upstream-hosted callback cannot pass these gates alone.
4. **Performance.** Measure verified equivalent work on named release binaries and the same hardware. Separate complete-command startup/throughput/peak memory from library callbacks, codec kernels and hardware acceleration. Preserve source/compiler identity, native fallbacks, raw results and uncertainty. The component counts measure none of these properties.

## Reproduce or update

`inventory.py` reads the archive cached by `reference.py`, which downloads the upstream commit by its full SHA. It runs only the eleven `configure --list-*` queries in a temporary directory, checks each result against its upstream extern declarations, reads the source registries and Makefiles, and validates every claimed evidence path. It does not build or benchmark FFmpeg. A clean checkout at the exact upstream revision can be supplied with `--upstream`. [Generator](../inventory.py)

```sh
python3 ports/ffmpeg/inventory.py --check
python3 ports/ffmpeg/inventory.py --component decoders:h264
python3 ports/ffmpeg/inventory.py --component hwaccels:h264_vaapi
python3 ports/ffmpeg/inventory.py --write
```

To promote a component, update `VIVE_BASE` and the role-specific `CLAIMS` (or library-specific `LIBRARY_PROFILES`) after the implementation and its scoped evidence are committed. Name the registered or standalone path, native responsibilities, supported domain and applicable validation. Run `--write` to refresh the JSON and the generated table, then `--check`. Only named claims are maintained; the complements and totals are derived. Unqualified changes stay out of the numerator. A new upstream pin requires rechecking the source registries, public headers and retained profile semantics.
