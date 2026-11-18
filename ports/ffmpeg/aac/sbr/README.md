# HE-AAC spectral band replication and parametric stereo

The registered floating-point and fixed-point AAC decoders share the Surface spectral band replication header reader. It reads both AAC and USAC forms, retains fields inherited from the enclosing element, and selects when the limiter table needs rebuilding. [SBR header](header.vive)

The parametric stereo reader decodes inter-channel intensity, coherence and phase over successive envelopes. It preserves the prior frame for time-differential parameters, synthesizes the final envelope when needed, and clears unusable parameters on malformed input. Surface installs the SBR and PS codebooks using their canonical lengths and required root widths. FFmpeg supplies its VLC table builder, bitreader and native decoder storage. The ordinary AAC decoder calls the same reader for both arithmetic profiles. [PS syntax](ps.vive)

AAC extension decoding and USAC share the same channel scheduler. Coupled pairs carry one time grid and interleaved envelope/noise payloads. Uncoupled pairs carry two grids and send both envelopes first. The spectral workers build those grids, read the inverse-filter modes and reconstruct the quantized levels across frames and frequency resolutions. [Frame and channel control](frames.vive) · [Grid](grid.vive) · [Level decoding](scales.vive)

The frequency planner derives the high-, low-, noise- and limiter-band edges from the stream's sampling frequency and spectrum parameters. It constructs source patches for high-frequency generation. The floating profile uses the platform's binary32 logarithm and power functions. The fixed profile computes its specified integer logarithm and exponential recurrences. [Frequency tables and patch construction](bands.vive) · [Band arithmetic](bandmath.vive)

The reconstruction stage advances each channel's analysis and synthesis filter banks, transfers low- and high-frequency subbands between the two history banks, and expands envelope, noise and harmonic levels onto QMF bins. The fixed decoder preserves the mantissa and exponent of FFmpeg's SoftFloat format throughout energy estimation. AVTX and the vector DSP callbacks supply the transform and vector operations selected by FFmpeg. [Filter banks](filterbank.vive) · [Energy mapping and estimation](energy.vive) · [Frame application](apply.vive)

The SBR numerical workers dequantize the transmitted levels, predict high-frequency subbands and assemble each envelope with noise or a sinusoid. The SBR DSP workers supply QMF permutations, band energy, covariance and the sample operations used during assembly. [Numerical reconstruction](numerics) · [QMF and subband DSP](dsp)

Parametric Stereo reconstructs a second channel from the first. Its hybrid filter bank splits the lowest bands, decorrelation creates a second signal with the required delays, and the stereo matrix mixes the two channels using the transmitted parameters. The same module supplies the initialization-time coefficients when FFmpeg generates tables at runtime. [Parametric Stereo reconstruction](ps_reconstruction/README.md)

To compare the registered products with FFmpeg 8.1.1, use the upstream AAC FATE samples. The direct test also compares partial parser state at the point FFmpeg logs an error.

```sh
python3 ports/ffmpeg/aac/sbr/tests/syntax.py "$STOCK" "$VIVE" "$LINK"
python3 ports/ffmpeg/aac/sbr/ps_reconstruction/check.py "$STOCK" "$VIVE" "$SAMPLES"
make -C "$VIVE" fate-aac SAMPLES="$SAMPLES"
```
