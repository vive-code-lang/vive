# Forward DCT

FFmpeg encoders use an `FDCTDSPContext` to transform a signed 8×8 block in place. One callback treats the block as a picture. The other combines pairs of scan lines and transforms the two interlaced fields separately (the DV 2-4-8 DCT). Core exports both through the same byte-span ABI. [Integer transforms](integer.vive) · [Floating-point AAN](faan.vive)

The Surface dispatcher chooses the transform from the bit depth, FFmpeg’s `-dct` option, the configured algorithms and the detected CPU features. Fast integer, accurate integer and floating-point AAN use different rounding rules. The SSE2, NEON and AltiVec algorithms also produce distinct coefficients on some inputs. Their arithmetic is written in Surface. The small C adapter supplies FFmpeg’s runtime CPU flags and fills its callback table. It keeps the original callback addresses because the MPEG and ASV encoders use those addresses to select their quantization matrices. [Selection](dispatch.vive) · [SSE2](sse2.vive) · [NEON](neon.vive) · [AltiVec](altivec.vive) · [FFmpeg binding](fdct_vive_adapter.h)

Build the provider through `ports/ffmpeg/upstream/media_build.py`. With matching FFmpeg 8.1.1 stock and Vive build directories, run the callback and coefficient comparison:

```sh
python3 ports/ffmpeg/fdctdsp/check.py \
  --stock "$STOCK_BUILD" --candidate "$VIVE_BUILD" --work "$RESULTS"
```

Add `--dv-sample "$FATE_SAMPLES/mpeg2/mpeg2_field_encoding.ts"` to byte-compare four frames from each of the accurate and fast integer DV encoders. The recording is bottom-field-first PAL and exercises both scan-line layouts. The supplied builds must support decoding the sample and encoding PAL DV.

The accurate and fast integer transforms retain the Independent JPEG Group terms. The AAN transform uses the ISC terms. See the accompanying [IJG notice](IJG-LICENSE.txt), [AAN notice](ISC-LICENSE.txt) and [NEON notice](NEON-LICENSE.txt). The source files carry the terms for the other ports.
