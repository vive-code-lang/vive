# Codec utilities

This provider implements the remaining non-thread helpers in FFmpeg 8.1.1's `libavcodec/utils.c` alongside the codec geometry, duration, thread-frame and start-code providers.

`bytes.vive` covers padded allocations, Xiph lacing, pair lookup and native-endian field access. `metadata.vive` handles codec classification, descriptor/decoder/encoder name lookup, profiles, hardware configurations, CPB properties and frame matrix side data. `clock.vive` converts up to three SMPTE clocks to their 16-byte SEI payload with the standard checked bit writer. It calls libavutil's timecode service for frame-rate-specific timecode fields.

The codec side-data writers reject truncated matrix and timecode cells. A prefix too long to contain the SEI payload returns an allocation error without allocating. The pinned source overflows a buffer or pointer in these cases.

Use `ports/ffmpeg/avutil/compare_client.py` with `check.c` to compare stock and registered public clients. Its optional `short-matrix`, `short-clocks` and `prefix-overflow` cases exercise the corrected errors. The normal trace includes the real codec registry, synthetic duplicate profiles and hardware choices, allocation refusal, and 400 SEI configurations. The name fallback fixture can additionally supply a descriptor, decoder and encoder independently.
