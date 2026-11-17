# Codec audio duration and bitrate

This provider implements the six FFmpeg 8.1.1 helpers for exact and estimated sample widths, PCM codec selection, packet duration from either AVCodecContext or AVCodecParameters, and coded bitrate.

`widths.vive` holds the sample-width and endian mappings. `durations.vive` identifies the measurement unit and coefficients for each codec. `duration.vive` shares the arithmetic between the context and parameter APIs, including whole coded blocks, per-channel headers, variable bit widths, sample-rate ratios and coded frame-size fallback. Intermediate narrowing and signed division are explicit, so size-only counts and potentially negative header adjustments preserve their respective division semantics. An unusable sample unit or unavailable pixel descriptor gives an unknown result of zero.

Use `ports/ffmpeg/avutil/compare_client.py` with `check.c` and the stock and registered builds. It exercises every codec descriptor, both duration APIs, all PCM format/endian pairs and all pixel descriptors for bitrate estimation. The `defined` argument omits large counts that can overflow the pinned native expressions for sanitizer comparisons. The candidate's `zero-unit` and `missing-format` cases exercise an overflowing DVD sample width and an unavailable bitrate pixel descriptor.
