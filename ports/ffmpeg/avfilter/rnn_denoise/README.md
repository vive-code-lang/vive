# RNNoise speech denoising

The registered `arnndn` filter reads a text model, tracks each channel's pitch and spectral history, calculates features, runs the recurrent layers and synthesizes a frame. The [channel driver](channel.vive) coordinates these stages. FFmpeg supplies frame allocation, graph scheduling, FFTs, vector DSP and the model file. See [COPYING.rnnoise](COPYING.rnnoise) for the source notices.

The [model reader](model.vive) sign-extends each parsed 32-bit weight before floating conversion. The [band reduction](spectral.vive) takes one frequency band per call and carries two typed float sums. This lets the native compiler vectorize the ordered sums in the same way as the stock filter. The high-pass recurrence retains both coefficient products, including multiplication by unity, because contraction changes the rounding of later samples.

```sh
python3 ports/ffmpeg/avfilter/rnn_denoise/check.py "$OUT/stock/ffmpeg" "$OUT/vive/ffmpeg"
```

On M5 Max and Xeon this compared 27 PCM or frame-CRC outputs, 140 frame records and seven refusals. Another 24 stereo cases used four model shapes and six seeds for 150 frames plus a partial tail. Their PCM outputs matched on both machines.

## Check retained state

```sh
python3 ports/ffmpeg/avfilter/rnn_denoise/check_state.py "$OUT/stock" "$OUT/vive"
```

The probe loads the private layout and reads state after each frame through the registered filter graph. This keeps instrumentation outside the arithmetic under test. An isolated call to the original pitch helpers changed Clang's inlining decisions on M5 and hid a difference. In the graph, the first dot product in period refinement accumulates energy and correlation using scalar fused multiply-add. Its order affects the gain used on the next frame. The Surface center reduction requests sample order and leaves the subperiod search vectorizable.

Before this change the retained pitch gain differed in 90 of 240 frames on M5. Afterward all 3,696,000 observed bytes matched on M5 and Xeon. The transcript includes high-pass state, analysis and pitch history, period and gain, cepstra, spectral gains, synthesis memory, output history and PCM. Its inputs move through harmonic, noise, low-amplitude, impulse and chirp segments.
