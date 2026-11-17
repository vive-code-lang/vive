# VP3, VP4 and Theora

These decoders use the same 8×8 fragment grid. Sixteen fragments form a superblock. VP3 and Theora code runs of superblock and fragment flags. VP4 codes macroblock runs and four-bit fragment patterns. Each stream then supplies motion modes, quantizer choices and coefficient tokens.

[The decoder](decoder/frame.vive) drives these stages, frame references, thread handoff and recovery. [Context setup](decoder/context.vive) derives the luma and chroma grids and selects the stream’s quantization and entropy tables. [Fragment mapping](decoder/layout.vive) lays out each superblock in Hilbert order. [Block modes](decoder/blocks.vive), [VP4 patterns](decoder/vp4.vive) and [motion](decoder/motion.vive) update the fragments that the [coefficient decoder](tokens) and [slice renderer](render/slice.vive) consume. The renderer uses the shared [reconstruction DSP](dsp) for inverse transforms and loop filtering.

Theora’s [identification header](theora/header.vive) supplies coded and visible geometry, crop, frame rate, color and subsampling. Its [setup packet](theora/setup.vive) carries quantization ranges, base matrices and 80 Huffman trees. [Extradata handling](theora/extradata.vive) uses the shared Xiph header splitter. Midstream packets and initial codec setup call the same header readers.

Run the registered FFmpeg FATE references and compare decoded bytes and public frame state against an unmodified build:

```sh
make -C "$CHECKED" SAMPLES="$FATE_SAMPLES" fate-vp3 fate-vp4
python3 ports/ffmpeg/vp3/decoder/check.py --stock "$STOCK" --checked "$CHECKED" \
  --samples "$FATE_SAMPLES" --work "$OUT/frames"
python3 ports/ffmpeg/vp3/theora/check.py --stock "$STOCK" --checked "$CHECKED" \
  --include "$CHECKED_HEADERS" --samples "$FATE_SAMPLES" --work "$OUT/headers"
```

The frame comparison exercises normal and multithreaded decoding, nonkey-frame skipping, flush, refused allocation, damaged input and in-band Theora configuration. Pass `--reference-encoder /path/to/ffmpeg` to generate independent 4:2:2 and 4:4:4 streams with libtheora. The header comparison observes the complete quantization and Huffman tables, bit position and metadata after both successful and failed reads.
