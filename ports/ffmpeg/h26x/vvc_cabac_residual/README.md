# VVC residual CABAC

[decode.vive](decode.vive) drives the registered VVC residual reader. It chooses
the transform extent and coefficient groups, locates the last significant
coefficient, and updates the decoder's transform-selection flags. It also owns
the joint-chroma, transform-skip, CU/SBT, LFNST, MTS and end flags that follow
the residual syntax in FFmpeg.

[regular.vive](regular.vive) decodes the ordinary reverse-scan significance
and magnitude passes, dependent quantization and hidden signs.
[skip.vive](skip.vive) handles the forward transform-skip passes, their
shared bin budget, BDPCM and neighboring-level prediction.
[coding.vive](coding.vive) supplies the context increments, Rice adaptation
and coefficient codes. Both paths use the shared VVC context names and CABAC
bin reader in [vvc_cabac](../vvc_cabac/).

The adapter passes FFmpeg's live CABAC context and writes coefficients directly
into the native transform block. The temporary coefficient workspace uses byte
planes for flags, signs and first-pass levels and a 32-bit plane for magnitudes.
It occupies 29,344 bytes at the largest transform. The decoder publishes scan
extents and Rice history after a completed block.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cabac_residual.build /tmp/vvc-residual/link
python3 ports/ffmpeg/h26x/vvc_cabac_residual/check.py "$STOCK" "$SURFACE" "$FATE_SAMPLES"
```

Use FFmpeg 8.1.1 with the VVC demuxer, parser, decoder, scale filter, rawvideo
encoder and framecrc muxer. Apply `ffmpeg.patch` and enable
`--enable-libvive-vvc-cabac-residual` in the Surface build. The probe compares
coefficient arrays and guard cells, every probability state, cursor, bin
budget effects, scan extents, transform flags, persistent history and exact
termination counts. The 32 upstream VVC FATE targets check decoded pictures.
