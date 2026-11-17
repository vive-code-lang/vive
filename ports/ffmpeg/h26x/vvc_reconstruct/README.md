# VVC coding-tree reconstruction

The VVC decoder calls `ff_vvc_reconstruct` once per coding-tree unit. `driver.vive` visits its coding and transform units in decode order, selects luma or chroma prediction, records reconstructed areas, applies the inverse transform, and releases the coding-unit list. `copy.vive` places palette samples and computes split copies across the intra-block-copy ring. Palette scaling and dequantization share the coefficient scale in `../vvc_quant.vive`.

The adapter borrows FFmpeg's coding-unit and frame objects. The existing prediction and transform DSP tables, plane-copy implementation, and pooled release operation sit behind that boundary. The neighboring inverse-transform and spatial-prediction providers can be enabled independently.

Build `python3 build.py {stock,vive} --archive FFmpeg-8.1.1.tar.gz --out OUT`. Run `python3 check.py OUT/stock OUT/vive` to compare coding-unit traversal, all three reconstructed planes, the virtual IBC buffer and palette scales against the pinned C implementation. This client records the neighboring DSP calls and compares full buffers, including padding. Use `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for complete decoded-frame references.
