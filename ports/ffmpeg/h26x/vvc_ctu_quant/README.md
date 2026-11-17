# VVC coding-unit quantizers

`quant.vive` predicts the luma quantizer from the quantization group, tile and neighboring coding units. It applies a coded delta and reports the decoder's invalid-data error before committing an out-of-range delta. For chroma it samples either the active luma quantizer or the center of the block, then applies sequence, picture, slice and local offsets. `grid.vive` updates the shared coding and transform maps, including narrow intra subpartitions.

Build both modes with `python3 build.py {stock,vive} --archive ffmpeg.tar.gz --out OUT`. `python3 check.py OUT/stock OUT/vive` drives the same signed deltas into the original and checked implementations and compares mutated state, including partial state on refused deltas. `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` checks complete decoded frames.
