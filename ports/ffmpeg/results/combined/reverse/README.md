# Media release with reverse byte maps and QOI output

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../../../core/runtime/README.md)

These runs used FFmpeg 8.1.1 (`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`) and Vive `fc65c01c0218edebe81aa1181edcd720a85448f2` on macOS arm64. The optional commands came from `e8fa3ab15fe8870058a99dba674c7db2ae39c569`, which has the same Core sources. Stock and Vive used fresh paired builds for each configuration. [Build procedure](../../../upstream/media.md) · [Earlier release and build provenance](../twelve/provenance.md)

| Registered components | Decoders | Encoders | Demuxers | Muxers | Filters |
|---|---:|---:|---:|---:|---:|
| Restricted stock and Vive | 15 | 13 | 16 | 16 | 21 |
| Built-in stock and Vive | 502 | 176 | 359 | 181 | 443 |

Thirteen FFmpeg objects referenced 31 distinct Vive entry points. The same stock objects referenced none. Each pair exposed the same registered names. Most registered components are native FFmpeg. The checked paths here include G.711, QOI, IMA WAV, FLAC, PCM24, S16 volume, YUV4MPEG2, H.264/HEVC packet parsing, two H.264 inverse transforms, PNG filters and RGB24 QTRLE. [Restricted build](checked-build.json) · [Built-in build](builtin-build.json) · [Restricted pipelines](checked-pipelines.json) · [Built-in pipelines](builtin-pipelines.json)

| Command or component | Result |
|---|---|
| Combined audio and video | The stock and hybrid MOVs matched byte for byte. The command recovered 26 packets, 13 PNG images and three FLAC frames. [Combined command report](combined-commands.json) |
| Packet probe | Thirteen stock comparisons, 11 input failures and eight rejected checked clients. [Sanitized report](probe-sanitized.json) |
| Horizontal flip | Twenty successful cases, nine errors and three injected row failures. [Release report](filtered-release.json) · [Paired M5 and Xeon measurements](../../transcode/hflip/optimization/) |
| Raw video output | Fifteen stock byte comparisons, 15 input/output failures and 21 injected failures. [Sanitized report](unfiltered-sanitized.json) |
| Matroska copy | Fifteen accepted selections, seven real failures and 19 injected failures, plus a successful retry when the demuxer returned `EAGAIN`. [Sanitized report](remux-sanitized.json) |
| Static PNG | Thirty-eight independently drawn images, 42 malformed cases, four policy cases, six unsupported inputs and 13 supported cases from the 39 generated FATE fixtures. [Sanitized report](png-final-sanitized.json) |
| WAVE streaming | Sixteen file and pipe comparisons. Each of four live pipes emitted 4,096 stereo sample frames before stdin closed. [Pipe report](wave-final.json) |
| QOI output | All 70 compared packets matched stock and decoded to the original pixels. Live and failing sinks also exercised complete-packet publication. [Functional evidence](../../transcode/qoi/) · [288 process observations](../../transcode/qoi/bench.md) |

The sanitized runs instrumented the checked programs and their C hosts. The linked FFmpeg archives retained their release flags. The reverse-map horizontal-flip C translation unit matched the timed implementation byte for byte. The reverse-map fixture also checked traversal order and the destination prefix left by a failing mapper. [Reverse map implementation and controls](../../transcode/hflip/optimization/)
