# ProRes RAW

The Surface frame reader checks the packet header, selects the quantizer, indexes tiles, and submits each frame to software or the selected FFmpeg hardware accelerator. The software tile reader reconstructs the four Bayer components from their DC differences, AC levels and runs. FFmpeg supplies the frame, the thread scheduler, and each component’s block output callback. The combined build uses the Surface ProRes inverse transform for that callback. [Frame reader](frame.vive) · [Tile reader](tile.vive) · [Entropy decoder](entropy.vive) · [Block transform](../dsp/idct.vive)

A tile contains 1, 2, 4, 8 or 16 blocks per component. A row ends with the largest groups that still fit. A 48-pixel row has two tiles, 32 pixels wide and 16 pixels wide. The tile’s block count determines both its destination column and the order in which it decodes coefficients. FFmpeg 8.1.1 inferred the count again from the remaining image width. At some right edges that let the coefficient reader index past the scan table. The native backport carries the decoded tile exponent through the software and Vulkan paths and rejects exponents above four. [Upstream tile correction](https://github.com/FFmpeg/FFmpeg/commit/d8cb567171e3f3d87414f01eeeb3c3cafff0f173) · [Upstream exponent check](https://github.com/FFmpeg/FFmpeg/commit/d3f59f9b7fdc09090970b314cde58c906cc86efd)

The entropy reader distinguishes a component’s coded length from bytes accessible for lookahead. A final codeword can observe bytes belonging to the next component or tile. When extracting a tile as a test case, preserve its following packet bytes.

## Compare registered decoders

Pass the two FFmpeg build directories from the combined builder. The check writes small packets with different DC and AC values in each tile and Bayer component. It decodes each tile separately with the stock decoder, assembles the reference image, and compares every visible sample with the Surface result. The cases include cropped rows and images wider than one full tile.

```sh
python3 ports/ffmpeg/prores/raw_decoder/check.py \
  --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/prores-raw-check
```

Use `--camera-packet FILE` to include an original `aprn` elementary packet. One qualified example is video sample 64 of Ling Chen’s 8K, 60 fps DJI Inspire 3 clip. Bytes 427209952 through 433878015 inclusive contain the complete 6,668,064-byte sample. It produces an 8192×3424 Bayer frame. [DJI sample page](https://www.dji.com/inspire-3/samples) · [Original camera clip](https://terra-1-g.djicdn.com/851d20f7b9f64838a34cd02351370894/630sample/nature11-A005C0032_230327_4U1Q.MOV)
