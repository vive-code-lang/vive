# VVC inter coding-unit syntax

`driver.vive` decodes the choice between a merge candidate and an explicit motion vector. It then derives decoder motion-vector refinement (DMVR) and bidirectional optical flow (BDOF), updates the predictor history, and copies the affected rectangle into the reference picture’s motion grid.

`merge.vive` handles regular, subblock, geometric, combined intra/inter and intra-block-copy merge syntax, including prediction-distance scaling of motion-vector differences. `coded.vive` reads the interleaved CABAC magnitudes and signs for both axes, derives symmetric or affine control-point differences and applies the selected precision. FFmpeg supplies the CABAC readers, motion candidate workers, and native frame objects through `inter_adapter.h`.

From this directory, run `python3 build.py stock --archive FFmpeg-8.1.1.tar.gz --out OUT` and repeat with `vive` in place of `stock`. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for whole decoded-frame references. `python3 check.py OUT/stock OUT/vive /path/to/fate-samples` compares CABAC state and byte position, flags, motion vectors, reference indices and history at each inter coding unit on six streams. Use `--case RELATIVE_PATH` to investigate another stream.
