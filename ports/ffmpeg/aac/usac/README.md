# Unified Speech and Audio Coding (xHE-AAC)

FFmpeg’s native AAC decoder accepts USAC configuration and frames through checked Surface procedures. The configuration parser handles channel maps, SBR and stereo defaults, escaped fields and loudness extensions. A frame controller resolves audio and extension elements, drives per-channel spectral or LPD decoding, and publishes the frame through the existing AAC decoder.

The arithmetic decoder carries a 16-bit interval and context history between spectral groups. It searches the descending probability tables, expands escape symbols, restores sign bits and publishes native float coefficients. The frequency-domain workers apply scalefactors, noise filling, complex stereo prediction and IMDCT scheduling. Spatial framing calls three shared MPS entropy and index-mapping interfaces. FFmpeg supplies its bit-reader ABI, frame and refstruct ownership, VLC and transform services. The dequantizer uses the platform’s double-precision `cbrt`.

## Verification

With the registered stock and Vive FFmpeg 8.1.1 builds beneath `OUT`, run the comparisons from the repository root.

```sh
python3 ports/ffmpeg/aac/usac/check.py --build "$OUT" --samples "$FATE_SAMPLES/aac/usac" --out "$OUT/results"
```

The arithmetic and LPD probe checks probability models, state and cursor updates, truncated reads and FAC words. A 512-case spatial probe checks the full framing state, return value and cursor. The registered comparison retains each native planar float sample, channel count, timestamp and s16le output. On the Apple M5 Max, the six supported original recordings and two sets of three exhale SBR recordings produced identical native frames (38,941,632 bytes including headers) and 19,428,672 s16le bytes. Both decoders rejected the seventh original recording at open because FFmpeg 8.1.1 lacks `loudnessInfoV1`. The [reconstruction oracle](reconstruction/) also checks 96 direct DSP cases. Reproduce the stereo and mono SBR inputs with the [media generator](../sbr/tests/usac_media.py).
