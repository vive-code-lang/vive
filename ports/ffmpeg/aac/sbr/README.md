# HE-AAC spectral band replication and parametric stereo

The registered floating-point and fixed-point AAC decoders share the Surface spectral band replication header reader. It reads both AAC and USAC forms, retains fields inherited from the enclosing element, and selects when the limiter table needs rebuilding. [SBR header](header.vive)

The parametric stereo reader decodes inter-channel intensity, coherence and phase over successive envelopes. It preserves the prior frame for time-differential parameters, synthesizes the final envelope when needed, and clears unusable parameters on malformed input. FFmpeg supplies the initialized Huffman tables, bitreader and native decoder storage. The ordinary AAC decoder calls the same reader for both arithmetic profiles. [PS syntax](ps.vive)

AAC extension decoding and USAC share the same channel scheduler. Coupled pairs carry one time grid and interleaved envelope/noise payloads. Uncoupled pairs carry two grids and send both envelopes first. The spectral workers build those grids, read the inverse-filter modes and reconstruct the quantized levels across frames and frequency resolutions. [Frame and channel control](frames.vive) · [Grid](grid.vive) · [Level decoding](scales.vive)

To compare the registered products with FFmpeg 8.1.1, use the upstream AAC FATE samples. The direct test also compares partial parser state at the point FFmpeg logs an error.

```sh
python3 ports/ffmpeg/aac/sbr/tests/syntax.py "$STOCK" "$VIVE" "$LINK"
make -C "$VIVE" fate-aac SAMPLES="$SAMPLES"
```

Band construction, QMF and reconstruction kernels have their own entry points in FFmpeg.
