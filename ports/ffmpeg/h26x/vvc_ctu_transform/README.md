# VVC transform-unit syntax

`syntax.vive` creates the decoder's pooled transform units and coefficient blocks in coding order. It handles oversized, skipped, intra-subpartition and subblock transform trees. At each leaf it decodes luma and chroma coded-block flags, chooses joint chroma residuals, updates quantizers, and sends coded coefficients to the CABAC residual decoder. This parser feeds the separate inverse transform used during reconstruction.

Build stock and Vive with `python3 build.py {stock,vive} --archive ffmpeg.tar.gz --out OUT`, then run `python3 check.py OUT/stock OUT/vive`. The direct client compares complete transform trees, full component size maps and coefficient addresses relative to each frame arena. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for complete frames.
