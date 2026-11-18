# VVC sequence parameters

The decoder caches a derived SPS for each sequence-parameter-set ID. `sequence.vive` decides when an ID can be reused or replaced, derives pixel and coding-tree geometry, and constructs the chroma QP maps. It also derives the picture-order range, merge limits, luma-adaptive filter thresholds and stream aspect/color information. The adapter supplies FFmpeg’s pixel descriptors, codec context and reference-counted storage.

The original decoder flattened SPS derivation errors to `ENOMEM`. Both the checked and selectable native implementations propagate the error from the failed operation. An unsupported 16-bit sequence returns `AVERROR_INVALIDDATA`, an invalid chroma QP map returns `EINVAL`, and allocation failure returns `ENOMEM`. Frame decoding supports 8-, 10- and 12-bit samples.

Build with `python3 build.py vive --archive FFmpeg-8.1.1.tar.gz --out OUT`. Run `python3 check.py STOCK/stock OUT/vive` to compare the complete derived SPS, exported stream metadata, cache identity and ownership against pinned FFmpeg. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for the original decoded-frame references.
