# Codec frame geometry

This provider owns five operations in FFmpeg 8.1.1's `libavcodec/utils.c`: coded and display dimensions, sample aspect ratios, both public frame-alignment calls, and audio frame views over caller-owned samples.

`formats.vive` lists pixel-format families, codec block-size overrides and edge-emulation requirements. The same checked alignment procedure serves both public APIs. It applies the codec's width and height rules in FFmpeg order, including when the output locations overlap. The stride comes from the target FFmpeg build. A missing pixel descriptor uses the un-subsampled default that the detailed alignment API already supports.

`geometry.vive` also validates coded dimensions and aspect ratios through libavutil, and constructs packed and planar AVFrame sample views through its public sample-format services. Sample storage remains borrowed. The wrapper allocates a table of plane pointers when planar audio exceeds the inline capacity.

Use `ports/ffmpeg/avutil/compare_client.py` with `check.c` and the stock and registered builds. Its compact binary trace covers all 267 descriptors, all codec-specific layout rules, overlapping outputs, dimension and aspect-ratio refusal, and audio shape, size and allocation cases. The candidate's optional `unknown-format` case exercises the missing descriptor. The pinned stock convenience wrapper dereferences it.
