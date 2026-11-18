# AAC encoder quantization helpers

Both FFmpeg AAC coders share the same spectral band constraints and cost cache. Enable
`--enable-libvive-aac-encoder-quant-state` to use the Surface implementations at the
ordinary encoder, intensity stereo and temporal noise shaping call sites.

| Source | Responsibility |
| --- | --- |
| [bands.vive](bands.vive) | Link nonzero spectral bands across window groups and check whether a replacement or removal keeps adjacent scalefactors within their encoded delta range. |
| [cache.vive](cache.vive) | Reuse a band cost only when the generation, codebook and rounding mode match. Reset the table when the 16-bit generation wraps. |
| [metrics](metrics/) | Quantization, codebook choice, scalefactor limits, nearest coefficient, window peak and form factor. The two-loop search shares the window statistics. |

The cache keeps the rate-distortion cost, bit count and energy in FFmpeg's original entry.
On a miss the existing spectral quantizer writes directly into those output fields.
Selecting the spectral provider routes that calculation through Surface too. A caller
can request either auxiliary result on a later cache hit.

Given a configured stock build and a build with the provider enabled, run these from
the repository root. Each build needs `ffmpeg`, `ffprobe` and the matching static libraries.

```sh
python3 ports/ffmpeg/aac/encoder/quant_state/tests/check.py \
  --stock "$STOCK" --vive "$CHECKED" --work-dir /tmp/aac-quant-state
python3 ports/ffmpeg/aac/encoder/quant_state/metrics/check.py "$STOCK" /tmp/aac-quant-metrics
python3 ports/ffmpeg/aac/encoder/check.py \
  --stock "$STOCK" --vive "$CHECKED" --report /tmp/aac-quant-encodes.json
```

The state check exercises generation rollover, finite cost limits, optional outputs,
linked window groups and scalefactor boundaries. It also verifies the original public
profile behavior. FFmpeg 8.1.1 encodes AAC-LC and MPEG-2 AAC-LC. It rejects Main and LTP.
The encoder comparison checks complete ADTS bytes, packet clocks and decoded PCM.
