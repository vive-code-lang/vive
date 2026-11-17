# TAK audio decoding

The `tak-decode` provider replaces FFmpeg’s registered TAK decoder and
`ff_takdsp_init`. It consumes the ordinary `TAKStreamInfo` and bit cursor from
the shared TAK frame header. FFmpeg still owns packet storage, AVFrame buffers,
thread setup and channel layout.

- [Entropy](residual.vive) decodes either a single prefix code or an independently selected code per partition. [Bit reads](bits.vive) use the original packet cursor and refill window, including at a truncated packet boundary.
- [Channel prediction](predict.vive) reconstructs the transmitted lattice coefficients, applies the signed-16 filter and integrates up to three differences. A subframe can carry fresh predictor history or use the preceding subframe.
- [Stereo reconstruction](stereo.vive) handles the side/mid, scaled and filtered stereo modes. [Frame handling](frames.vive) decodes the multichannel dependency order before it shifts and publishes the output planes.

Run the registered differential against a configured, built FFmpeg 8.1.1 tree. Supply the FATE samples directory containing `lossless-audio/luckynight-partial.tak`.

```sh
python3 ports/ffmpeg/tak/decoder/check.py --stock /path/to/ffmpeg-build \
    --samples /path/to/fate-samples --out /tmp/tak-decoder-check
```

The probe compares PCM, diagnostics, return codes and retained output through both the direct codec callback and the public send/receive API. Its fixtures cover the 51 entropy selectors, all predictor orders, reused history, multichannel dependency plans, truncated packets and allocator failures. The official recording also runs with one and four decoder threads. FFmpeg’s own targets are `fate-lossless-tak` and `fate-checkasm-takdsp`.

The checked implementations derive from FFmpeg 8.1.1’s `libavcodec/takdec.c` and `takdsp.c`, copyright 2012 and 2015 Paul B Mahol, under LGPL-2.1-or-later.
