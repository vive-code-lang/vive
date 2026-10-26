# FFmpeg 8.1.1 combined release on Apple arm64

The media sources and acceptance driver came from Vive `1a6d1a5aacf4714c9a90311cc5f0488ec213a630`. The ordinary-source Core compiler came from `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`. Both arms built FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` with zlib and the same enabled media components.

The focused build has 37 decoders, 35 encoders, 31 demuxers, 31 muxers and 21 filters per arm. The checked executable imports 69 Vive symbols across 16 registered caller objects. Stock imports zero. The paired commands compared FLAC, PCM, WAVE, MOV, Y4M, H.264, QOI, PNG/APNG and QuickTime Animation, including decoded bytes and timing. The focused configuration does not include MPEG-4/AAC in MP4. [Build and imported symbols](checked-build.json) · [Commands and media comparisons](checked-media.json)

The default built-in configuration on the same host has 502 decoders, 176 encoders, 359 demuxers, 181 muxers and 443 filters. Both builds registered the same names, and the same 16 caller objects had the expected imports. The full-configured pair passed those media cases plus an upstream MPEG-4/AAC MP4 pipeline, including reordered video timestamps and decoded audio. These executable counts include upstream implementations. [Built-in registry](builtin-build.json) · [Media comparisons](builtin-media.json)
