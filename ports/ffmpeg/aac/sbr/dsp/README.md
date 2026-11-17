# AAC Spectral Band Replication DSP

FFmpeg’s SBR decoder processes real and imaginary samples in a quadrature mirror filter bank. Its floating-point and fixed-point decoders use the same callback table. The checked workers cover four operations.

| Stage | Source | Role |
|---|---|---|
| Sample layout and synthesis | [QMF](qmf.vive) | Permutes complex samples, sums five analysis bands and combines synthesis halves. |
| Energy and covariance | [Float](corr_float.vive), [fixed](corr_fixed.vive) | Accumulates squared samples and computes the lag-one and lag-two correlations used for prediction. |
| High-frequency prediction | [Float](hf_float.vive), [fixed](hf_fixed.vive) | Predicts a complex sample from its two predecessors and the bandwidth-scaled coefficients. The input view starts two samples before the requested output interval. |
| Gain, harmonic and noise adjustment | [Float](hf_float.vive), [fixed](hf_fixed.vive) | Applies the envelope gain and noise sequence or one of four harmonic phases. The fixed decoder reports the first out-of-range shift and retains completed samples. |

The floating-point callback selected by FFmpeg affects addition order, fused operations and rounding. The scalar, SSE, AArch64 NEON, [ARMv7 NEON](arm) and [RISC-V vector](rvv) paths preserve those differences. The RISC-V path uses the active vector length and the hardware’s unordered reduction. FFmpeg 8.1.1’s native energy reduction lost live accumulator lanes when the last strip was shorter than the first. The [native correction](rvv/native-sum-square.patch) restores the live width for the final fold. On VLEN 128, three AAC conformance recordings distinguish the original and corrected implementations.

Run these checks after building stock and checked [AAC SBR](../README.md). `LINK` is the directory containing the checked SBR archive and headers.

```sh
python3 tests/synthesis.py "$STOCK" "$CHECKED"
python3 tests/correlation.py "$STOCK" "$LINK" --sanitizers
```

The first check calls the registered QMF, prediction, gain and noise callbacks with active CPU flags, then forces the portable paths. The second compares energy and all twelve covariance entries with FFmpeg, including entries the callback leaves untouched.
