# JPEG-LS encoder

FFmpeg's registered JPEG-LS encoder accepts 8-bit grayscale, native 16-bit grayscale, RGB24 and BGR24. Its `pred` option selects a maximum sample error of 0, 1 or 2.

[Image traversal](image.vive) carries each component's left-edge sample across rows, releases its scratch row before requesting the output packet, and propagates allocation errors. [Scanline coding](line.vive) shares gradient quantization and median prediction with the decoder. It updates the previous row with reconstructed values so that near-lossless predictions match what the decoder sees. [Entropy coding](entropy/write.vive) emits run and residual codes and updates their adaptive contexts. [Packet writing](packet/packet.vive) writes the marker segments, inserts JPEG-LS escape bits and returns the packet length.

The [registered adapter](jls_encode_registered.h) borrows each input row according to the AVFrame's signed stride and uses FFmpeg for packet allocation and ownership. The combined build also selects the [shared JPEG-LS state initialization](../jpegls_state/state.vive).

The [public encoder check](check.py) consumes the stock and substituted build directories, the CharLS 2.4.2 source tree and the [CharLS reference decoder](../jpegls_state/charls_reference.cpp). It compares full packets, frees each input frame after sending it, holds three output packets past encoder close, and checks decoded samples against the requested error. It also refuses the second packet allocation and checks the following frame. Both signs of the frame stride are exercised for each format.

```sh
python3 ports/ffmpeg/mjpeg/jpegls_encode/check.py \
  --stock "$build/stock" --vive "$build/vive" \
  --charls "$charls" --reference "$charls_read" --work "$work"
```
