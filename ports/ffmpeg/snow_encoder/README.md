# Snow video encoder

The [picture driver](frame.vive) chooses intra or predicted pictures, estimates
quality, codes motion, transforms the prediction residual, and reconstructs the
reference that later pictures will see. A scene change retries the picture as
intra. When the first rate-control pass changes the quantizer, the driver
restores the saved entropy models and rewrites the header and block syntax.

- [Symbol coding](entropy.vive) writes signed values and coefficient runs with
  the [shared range coder](../range_coder/README.md). The [header](header.vive)
  records decomposition levels, motion filters, reference counts and changes
  from the preceding picture.
- [Blocks](blocks.vive) write the motion tree. The [tree search](search_tree.vive)
  compares a split against intra and inter candidates using their actual
  range-coded lengths. [Refinement](refinement.vive)
  estimates how changing a block affects its neighbors, weighs distortion
  against estimated bits, and keeps the best candidate.
- [Quantization](quantization.vive) and [subband coding](coefficients.vive)
  handle scalar quantizers, reversible coefficient prediction, sparse runs
  and wavelet weights. The encoder uses the same [band arithmetic](../snow_context/band_values.vive)
  as the decoder.
- [Frame storage](lifecycle.vive) and [rate control](ratecontrol.vive) handle
  padded picture planes, allocation cleanup and the complexity estimate for
  FFmpeg’s rate controller. The registered encoder uses FFmpeg’s packet,
  frame, DSP and motion-search APIs.

## Qualification

Point `ARCHIVE` to the FFmpeg 8.1.1 source tarball and `OUT` to a scratch directory.

```sh
port=ports/ffmpeg/snow_encoder
python3 "$port/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$port/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$port/check.py" "$OUT/stock" "$OUT/vive" "$OUT/link/libvive_snow_encoder.a"
```

The [public codec check](packet_check.c) compares packet data and timing,
reconstructed picture planes, per-plane errors, and quality side data. It
exercises both wavelets, lossless coding, scene-change retries, motion-only
output, and skipped coefficient output. The [two-pass check](ratecontrol_check.py)
compares first-pass reports and second-pass encoded packets at two bitrates,
through both a file and a pipe.

FFmpeg 8.1.1 has two undefined cases in iterative motion search. It reads
uninitialized chroma colors when scoring gray intra blocks. Vive gives those
absent planes zero color. On an 84×52 4:1:0 input with four-vector search,
stock divided by zero in `get_dc` and requested a negative-length copy in
`get_block_rd`. Those packets have no stable stock output for comparison.
