# Combined FFmpeg 8.1.1 on Linux x86-64

The restricted FFmpeg build passed all 525 local FATE targets that emit an individual result. The default software build passed 2,750 of 2,765 ordinary targets. Its checked default FLAC encoder changed 14 upstream byte references, which kept one dependent Ogg seek test from running. The matching stock builds passed every ordinary target. [Per-target results](fate.tsv)

These binaries use FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`, the Vive port and standard library at `127e50ccb34c74efd6cb1a29c4f5945ac1faf27b`, and the Core compiler and runtime at `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`. Lean 4.19.0 built the compiler. Clang 18.1.3 and NASM 2.16.01 built FFmpeg. The eight runtime files were copied beside the application’s standard library. An initial runtime symlink made the CAVLC build select the compiler tree’s older bit reader. [Build and registry record](registry.json)

| Profile | ffmpeg stock / Vive, bytes | ffprobe stock / Vive, bytes | Decoders | Encoders | Demuxers | Muxers | Filters | BSFs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Restricted | 7,499,376 / 7,859,912 | 7,286,208 / 7,654,936 | 52 | 42 | 36 | 36 | 21 | 10 |
| Default software | 26,648,840 / 27,013,472 | 26,452,088 / 26,816,720 | 502 | 176 | 362 | 184 | 443 | 49 |

All four public lists of names matched within each profile across stock/Vive and `ffmpeg`/`ffprobe`. Each Vive build imported 131 distinct checked procedures at 140 imports across 34 FFmpeg object files. The same 34 stock objects imported zero. The registry counts include components still provided by upstream. A target-list command also emitted build steps during stock compilation. Recreating all seven static archives in each profile and relinking the four unstripped stock programs produced byte-identical files. [Restricted imports](checked-build.json) · [Default imports](builtin-build.json) · [Stock link check](stock-relink.json)

## Programs and media

- Both profiles matched stock on 34 option-group traces and six PCM commands through files and pipes. This cut predates the separate checked option-application work. [Restricted CLI](checked-argv.json) · [Default CLI](builtin-argv.json)
- The restricted pair passed eight media pipelines. The default pair also passed the MPEG-4/AAC MP4 case for nine total. The drivers compared output files, stock and Vive cross-decodes, packet times and H.264/PNG/QTRLE traces. The default FLAC case compares PCM, packet timing and STREAMINFO while allowing different compressed frames. [Restricted pipelines](checked-pipelines.json) · [Default pipelines](builtin-pipelines.json)
- The MOV subtitle filters exercised 65,536 encoder lengths and 196,608 combinations of declared and physical decoder lengths per library. Stock and Vive matched on 20 public packet/ownership cases, eight file/pipe conversions and two malformed-final-packet cases per profile. For both malformed inputs, both tools wrote `xy` and exited 183. The chomp and dump filters also matched on file and pipe commands. [Restricted BSFs](checked-bsf.json) · [Default BSFs](builtin-bsf.json)
- The separate `vive-ffmpeg` public and diagnostic parallel clients linked to the default hybrid libraries. They matched the stock MPEG-4 recoder on twelve media cases. The diagnostic client also exercised ten failure/cancellation paths, pipe handling and four native custody cases. [Standalone recode](linked-parallel.json)

## Upstream FATE

Each build ran `make -k fate SAMPLES=` against upstream’s unchanged references. The restricted catalog listed 526 names and the default catalog listed 2,766, each including the separately scheduled `fate-hwdevice` target. One available external QuickTime IMA sample also passed `fate-adpcm-ima_wav-stereo` on all four builds. The complete external sample collection and hardware suite remain ungraded. [FATE results](fate.tsv) · [External IMA case](external-ima.json)

The 14 default-build failures cover 12 physical outputs in IAMF, MP4 and Ogg. IAMF stereo grew from 14,426 stock bytes to 23,284 Vive bytes. Ogg FLAC grew from 13,516 to 64,178 bytes. Both decoders read both writers’ outputs. Every packet index, PTS, DTS, duration and flag matched, as did all 23,655,600 decoded bytes across the 60 audio/video streams in each pairing. [File sizes, streams and clocks](builtin-fate-crossdecode.json)

Replacing only `libavcodec/flacenc.o` in the hybrid link with the original stock object made the 14 upstream references and the dependent seek test pass. The FATE table retains the outcomes from the original Vive executable. [FLAC encoder control](builtin-flac-object-control.json)
