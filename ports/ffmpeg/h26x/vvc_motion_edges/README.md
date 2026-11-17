# VVC motion-compensation edges

`--enable-libvive-vvc-motion-edges` replaces the edge geometry at the start
of FFmpeg 8.1.1's `libavcodec/vvc/inter.c`. Surface reads the selected
subpicture, clips decoder-side motion-vector refinement to the subblock, splits
horizontal wraparound at picture boundaries, and selects the returned address
and stride. FFmpeg's VideoDSP copies and extends the requested pixels.

Run `python3 check.py STOCK_BUILD CHECKED_BUILD FATE_SAMPLES` for a direct
comparison with the original private worker and twelve damaged streams. The
direct probe compares the selected source pointer, stride, every VideoDSP
argument and the entire scratch buffer. Empty subpictures with inconsistent
pixel depths exercise the argument comparison without dereferencing invalid
geometry. Run `make fate-vvc SAMPLES=FATE_SAMPLES` in each configured build
for the upstream decoding references.

On macOS arm64 and Linux x86-64, 41,472 native cases matched the stock worker,
including 6,480 two-copy wraps. Another 13,824 malformed geometries produced
the same call arguments. The 12 damaged streams matched in exit status and
output. Each host passed all 32 stock and checked FATE targets and produced
2,344,017,408 matching raw video bytes. Linux compiled the portable
Surface-generated C with Clang.

The macOS build also passed these checks with the inter-prediction and
eight-root inter-pixel providers enabled together. In that build, the
inter-pixel probe compared 19,791 registered calls and 96,170,460 bytes of
output and guard storage.
