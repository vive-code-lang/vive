# RNNoise speech denoising

The registered `arnndn` filter reads a text model, tracks each channel's pitch and spectral history, calculates features, runs the recurrent layers and synthesizes a frame. The [channel driver](channel.vive) coordinates these stages. FFmpeg supplies frame allocation, graph scheduling, FFTs, vector DSP and the model file. See [COPYING.rnnoise](COPYING.rnnoise) for the source notices.

The [model reader](model.vive) sign-extends each parsed 32-bit weight before floating conversion. The [band reduction](spectral.vive) takes one frequency band per call and carries two typed float sums. This lets the native compiler vectorize the ordered sums in the same way as the stock filter. The high-pass recurrence retains both coefficient products, including multiplication by unity, because contraction changes the rounding of later samples.

```sh
python3 ports/ffmpeg/avfilter/rnn_denoise/check.py "$OUT/stock/ffmpeg" "$OUT/vive/ffmpeg"
```

On M5 Max and Xeon this compared 27 PCM or frame-CRC outputs, 140 frame records and seven refusals. Another 24 stereo cases used four model shapes and six seeds for 150 frames plus a partial tail. Their PCM outputs matched on both machines. A separate M5 trace found a difference in the internal pitch gain on six of twenty frames. For that input, the selected periods, features, gains applied to the spectrum and synthesized samples matched. Other inputs can exercise different rounding boundaries.
