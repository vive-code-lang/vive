# FFmpeg 8.1.1 port inventory

<!-- inventory-summary -->

At Vive `12901b65`, **0 of the 2,304 configurable upstream registry entries have a complete source-owned port**. Checked Vive code participates in 21 entries through a callback or shared helper. 6 more have a selected standalone implementation, 8 have documented native dispatch only, and 2,269 have no evidenced implementation or specifically attributed dispatch in this review. Each name, its implementation evidence and the unported complement appear in the [machine-readable inventory](inventory.json). [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

| Upstream role | Configurable names | Source-owned | Partial callback | Partial standalone | Foreign dispatch only | Unported |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| decoders | 607 | 0 | 11 | 0 | 1 | 595 |
| encoders | 275 | 0 | 5 | 0 | 1 | 269 |
| hwaccels | 77 | 0 | 0 | 0 | 0 | 77 |
| demuxers | 366 | 0 | 1 | 3 | 2 | 360 |
| muxers | 184 | 0 | 1 | 2 | 1 | 180 |
| filters | 593 | 0 | 1 | 1 | 0 | 591 |
| parsers | 68 | 0 | 2 | 0 | 0 | 66 |
| bsfs | 50 | 0 | 0 | 0 | 0 | 50 |
| protocols | 54 | 0 | 0 | 0 | 3 | 51 |
| indevs | 20 | 0 | 0 | 0 | 0 | 20 |
| outdevs | 10 | 0 | 0 | 0 | 0 | 10 |
| **Total** | **2,304** | **0** | **21** | **6** | **8** | **2,269** |

<!-- /inventory-summary -->

Each row counts a `(registry, name)` pair. An encoder and a decoder with the same name count separately. The 593 filter names come from `configure --list-filters`. FFmpeg also emits four mandatory registrations outside that list: `abuffer`, `buffer`, `abuffersink` and `buffersink`. They have no Vive implementation. A source name can require an optional library or a particular OS, architecture or driver. For example, the recorded macOS built-in stock/hybrid profiles expose the same 502 decoders, 176 encoders, 359 demuxers, 181 muxers and 443 filters. The restricted profiles expose 15/13/16/16/21 respectively. These are configured binary rosters. Identical rosters establish that registrations were preserved, irrespective of which implementation a command executes. [Built-in receipt](combined/reverse/builtin-build.json) · [Restricted receipt](combined/reverse/checked-build.json) · [How FFmpeg constructs the component lists](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/configure)

## How to read a claim

- **Complete source-owned** requires the whole named component in that direction, including its remaining setup, dispatch, options, refusal and supported-format behavior. The complete checked payload transforms for G.711 A-law/µ-law, packed PCM S24BE and QOI are recorded explicitly. Their registered FFmpeg paths still rely on native code for packet/frame handling and callback lifecycle. QOI’s checked decoder also has stricter malformed-input rules. [G.711](../upstream/README.md) · [PCM24](../upstream/pcm24.md) · [QOI](../upstream/QOI.md)
- **Partial callback** means a checked payload or helper runs in upstream. H.264 and HEVC parser/decoder entries share checked NAL extraction. H.264 also has two selected inverse-transform slots. The source still uses native picture decoding, syntax and other transforms. Each role appears once even if it contains multiple patches or serves both checked and native applications. The registered PNG/APNG change implements scanlines. The separate standalone PNG reader supports all 15 static color/depth combinations to RGBA8 with zlib inflation. Native-depth output, color management and APNG animation remain open. Selected FLAC/IMA/QTRLE, YUV4MPEG2 and S16 volume paths likewise carry explicit limits. [Static PNG cases](png/standalone/samples-macos.json) [NAL extraction](../h264_nal.md) · [H.264 transforms](../upstream/h264_idct.md)
- **Partial standalone** covers a checked implementation in a Vive command without an upstream registration replacement. For example, standalone WAVE and native FLAC containers handle selected profiles, and the linked application's horizontal flip supports selected RGB/YUV rows. The standalone Matroska probe reads MPEG-4 Part 2 and PCM16 packet payloads and clocks, but does not implement seeking, lacing, CRC validation or general metadata. The published two-stream recoder still uses native libavformat for Matroska. [Probe and test boundary](../matroska/README.md) [WAVE](../wav_stream.md) · [FLAC](../flac_output.md) · [Horizontal flip](transcode/hflip/README.md)
- **Foreign dispatch** identifies a demonstrated call into native code. The checked recode scheduler drains MPEG-4 and copies PCM, but libavcodec supplies MPEG-4 pictures and libavformat reads/writes Matroska. The checked ffprobe packet loop uses upstream demuxers. Merely linking a component, using stock to generate fixtures, or sharing a helper with an unqualified caller adds no coverage. [Two-stream result](recode/av/README.md) · [Packet probing](../packet_probe/README.md)

The inventory pins its Vive attribution separately from the upstream source. A profile carries its named acceptance evidence, which may have a different compiler revision. In particular, older map benchmarks used a compiler-side traversal that was removed at `fc13a806`. A linked registration, a generated C unit, an older result or a new workstream claim cannot establish current-source speed or whole-role equivalence. [Native lowering boundary](../../../core/runtime/README.md)

## Tools, libraries and hardware

All three upstream programs are named. The generator attributes all 30 checked-in `fftools` C translation units to their programs, including shared options, queues, formatters, scheduler, resource manager and playback renderer. It enumerates 198 distinct literal OptionDef spellings for ffmpeg, 81 for ffplay and 74 for ffprobe, including their common and conditional names. The FFprobe table has 66 section IDs and nine text formatters. These are source declarations. Dynamically resolved AVOptions, stream specifiers, alternate values and option interactions need their own behavioral tests. The Vive commands cover only the documented ffmpeg and ffprobe profiles. There is no admitted Vive ffplay. [Upstream programs and object membership](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/fftools/Makefile) · [Vive command profiles](../README.md)

| Library | Checked-in public headers | Generated public headers | Principal native responsibility |
| --- | ---: | ---: | --- |
| libavcodec | 25 | 0 | Codecs, packets, parsers, bitstream filters and codec acceleration |
| libavdevice | 3 | 0 | Device registration, capture/playback and controls |
| libavfilter | 5 | 0 | Graph construction, negotiation, scheduling, sources and sinks |
| libavformat | 4 | 0 | Format discovery, demux/mux, seeking, AVIO and protocols |
| libavutil | 99 | 2 | Frames, buffers, allocation, dictionaries, timing, formats and hardware contexts |
| libswresample | 3 | 0 | Audio conversion, mixing, resampling and delay |
| libswscale | 3 | 0 | Pixel scaling/conversion, colorspace, ranges and native CPU dispatch |

FFmpeg’s installation rules designate 142 checked-in public headers plus two generated libavutil headers, `avconfig.h` and `ffversion.h`. The inventory names each. None of the seven public library ABIs has been reimplemented as a whole. A header may contain many symbols, layouts and lifetime rules. The additional tables identify 14 hardware device types, 540 codec descriptors, 267 canonical pixel formats, 12 sample formats, 40 standard channel layouts and eight configure subsystems. The 137 optional external-library switches and 25 hardware-library switches describe dependencies, which can overlap the codec and hardware tables. The report also names all 113 upstream FATE makefile fragments; actual test targets depend on the build and available samples. No representation or dependency is added to the 2,304 role total. [Upstream install rule](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/ffbuild/library.mak) · [Hardware device types](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/hwcontext.c)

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

To promote a component, update `VIVE_BASE` and the role-specific `CLAIMS` after the implementation and its scoped evidence are committed. Name the registered or standalone path, native responsibilities, supported domain and applicable validation. Run `--write` to refresh the JSON and the generated table, then `--check`. Only named claims are maintained; the complements and totals are derived. Unqualified changes stay out of the numerator. A new upstream pin requires rechecking the source registries, public headers and retained profile semantics.
