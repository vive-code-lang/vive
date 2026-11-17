# VVC coding-tree decoder

`driver.vive` sequences CABAC initialization, filters, the coding tree, tile and slice termination, and prediction dependencies for each coding-tree unit. It also releases pooled coding and transform units in list order. `neighbours.vive` computes tile, slice and subpicture boundaries, selects adjacent samples, reads signed quantizers and initializes Rice coefficients.

The original parser, reconstruction and threading callers use their usual FFmpeg entry points. The adapter lends their tile maps, slice indices and coefficient arrays directly to Surface. The decoder uses whichever CABAC, filter and partition implementations the build selects.

Run `python3 build.py {stock,vive} --archive ffmpeg.tar.gz --out OUT` and `python3 check.py OUT/stock OUT/vive`. The direct client exercises interior and cropped boundary CTUs, tile/slice/subpicture coincidences, signed quantizers and Rice adaptation. Use `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for complete frames.
