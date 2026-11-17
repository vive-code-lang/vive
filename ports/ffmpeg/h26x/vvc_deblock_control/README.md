# VVC deblocking control

After the decoder derives boundary strengths, it filters the vertical and horizontal edges of each coding-tree unit. `schedule.vive` walks the luma grid and subsampled chroma grids. For each group of edges it computes the QP from the adjacent blocks, applies luma-adaptive offsets, resolves palette protection and filter lengths, then calls the original pixel DSP table. `thresholds.vive` contains H.266 Table 43.

The adapter exposes the native frame, parameter tables and signed strides. It passes the same four-lane parameter record to optimized or checked leaf callbacks. The neighbouring `vvc_deblock_strength` and `vvc_deblock_pixels` packages can be built independently.

Build both variants with `python3 build.py stock --archive FFmpeg-8.1.1.tar.gz --out OUT`, then repeat with `vive`. Run `python3 check.py OUT/stock OUT/vive` to compare the original callback sequence and active parameters on held-out coding-tree units. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for full decoded-frame references.
