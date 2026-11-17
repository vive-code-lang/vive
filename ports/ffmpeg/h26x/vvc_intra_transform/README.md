# VVC transform-block reconstruction

[reconstruct.vive](reconstruct.vive) chooses which luma and chroma blocks to reconstruct and in what order. It selects the transform type and schedules BDPCM, dequantization, joint-chroma prediction, LMCS, adaptive color conversion and residual addition.

[quant.vive](quant.vive) derives QP, selects the scaling matrix and scales the scanned coefficients. The palette decoder shares the same QP derivation. [lfnst.vive](lfnst.vive) selects the secondary transform using the coding-block prediction modes, gathers its diagonal inputs and places its outputs back in the block. [inverse.vive](inverse.vive) runs the horizontal and vertical transforms with the intermediate clipping and the distinct 1D and DC rounding rules.

The C adapter lends coefficient buffers, exposes the active coding and transform units, and calls FFmpeg’s installed 1D transform and picture operations.

From the repository root, set `ARCHIVE` to the pinned FFmpeg tarball, `OUT` to a scratch directory, and `SAMPLES` to the FATE sample tree. The native comparison opens the decoder and runs the original and checked transform and palette paths on the same inputs.

```sh
P=ports/ffmpeg/h26x/vvc_intra_transform
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE" --core core
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE" --core core
python3 "$P/check.py" "$OUT/src-stock" "$OUT/src-vive" "$OUT/stock" --link "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-vvc
```
