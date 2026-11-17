# VVC inter prediction

`blocks.vive` walks coding units and their motion subblocks. It schedules geometric and affine prediction, optional decoder-side vector refinement, regular prediction, and luma mapping. Combined inter/intra prediction runs later, when its intra neighbors are ready.

`regular.vive` binds the active reference lists, selects an ordinary or resampled predictor for each picture component, and derives the blend from the available intra neighbors. The decoder retains its motion fields, scratch buffers, and DSP table. The checked traversal uses those objects through typed adapters and preserves their addresses for adjacent reconstruction and filtering work.

Run `python3 build.py vive --archive FFmpeg-8.1.1.tar.gz --out OUT` to build the registered decoder. `python3 check.py STOCK/stock OUT/vive` compares real inter/CIIP output planes and stored motion fields across bit depths, chroma formats, signed strides, scaling, and missing references. `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` checks complete decoded outputs against FFmpeg’s original references.
