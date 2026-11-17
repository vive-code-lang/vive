# H.266 palette coding

The decoder uses palette coding for blocks with a small set of colors and separately coded escape samples. `entries.vive` selects colors from the previous block, reads new entries and saves unused predictors. `scan.vive` follows horizontal or transposed snake scans, decodes runs and raster indices in groups of 16, then writes each transform block’s palette or escape samples at its own chroma resolution. `decode.vive` ties these operations to the existing CABAC, quantization and pooled transform-unit interfaces.

The ABI borrows FFmpeg's palette records and coefficient planes directly. Colors use the frame's native sample width and byte order. Decode errors preserve completed state updates, including already-decoded escape samples and the predictor history. The original coding-tree entry remains `hls_palette_coding`.

```sh
python3 build.py vive --archive "$archive" --out "$out"
python3 check.py "$stock/stock" "$out/vive"
make -C "$out/vive" SAMPLES="$samples" fate-vvc
```

The direct control compares the pinned and checked procedures' CABAC queries, predictor state, allocation failures and entire coefficient buffers. The ITU PALETTE_A–E programs supply a separate test of real coded data. Each package includes per-picture component MD5 values and a whole-stream YUV MD5. [H.266.1 test descriptions, §6.6.5.3](https://www.itu.int/epublications/publication/itu-t-h-266-1-v3-2026-01-conformance-specification-for-itu-t-h-266-versatile-video-coding) · [VVdeC’s public list of conformance files](https://github.com/fraunhoferhhi/vvdec/blob/master/cmake/modules/define_bitstream_files.cmake)
