# VVC spatial prediction geometry

The VVC decoder uses nine entry points in `libavcodec/vvc/intra_utils.c` to choose prediction angles and determine how much of each reference edge is available. The checked implementation uses eight roots. Top and left edges share one search over the decoder’s reconstructed rectangles.

- `modes.vive` implements the matrix-prediction size class, angle and inverse angle, reference filtering, position-dependent prediction combination, and the angle adjustment for rectangular and partitioned blocks.
- `edges.vive` projects the decoder’s native rectangle list onto the requested edge, then applies the picture, coding-tree, tile and wavefront limits. It borrows the rectangle list in place.
- `vvc_intra_mode_adapter.h` connects these procedures to FFmpeg's original functions. The rest of the decoder and its public ABI are unchanged.

Build both variants with `python3 build.py {stock,vive} --archive FFmpeg-8.1.1.tar.gz --out OUT`. Run `python3 check.py OUT/stock OUT/vive` to compare directly with the pinned implementation, then `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for decoded-frame references.
